import SimdJson.Model.Stage2
import SimdJson.Model.Stage2Float

/-!
# The kernel's number parsing, as pure functions

`asm/stage2.S` reads a number in up to four stages:

1. the **fast parser** (macro `NUMBER`, once in the array handler and once in the object
   handler): NEON code that looks at up to 32 bytes from the first digit, handles integers of at
   most 18 digits, fractions with at most 19 significant digits and exponents of at most 3
   digits, and defers everything else;
2. the **generic parser** (`.Lnum_generic`): a byte loop for whatever the fast parser deferred,
   and for a number that is the whole document;
3. the **Eisel–Lemire arithmetic** (`Model/Stage2Float.lean`), which turns a significand and a
   decimal exponent into a double when 128 bits decide the rounding;
4. the **exact fallback** (`.Lfloat_exact_fallback`): re-reads the number's text and rounds it
   with 2,816-bit integer arithmetic.

This file transcribes stages 1, 2 and 4, label by label, into functions on bytes and natural
numbers, and states what is to be proved about them (pure, no machine state): together they
compute `numberAt`, the specification's number rule, exactly when the number is followed by a
terminator. The machine-code proof then only has to show that the registers compute these
functions.

Two things in here are not obvious from the specification:

* The fast parser reads the bytes at the buffer address, **padding included** (`rd`), and
  never compares a position with the end of the input. When a number runs up to the last byte of
  the input it may therefore take padding bytes for digits. `FastNumberCorrectStatement` says
  what is then true: the model fails on such a number anyway, and every byte from the number's
  start to the end of the input is a scalar byte — so there is no further index entry, the kernel
  reads sentinels next, and fails.
* The generic parser and the exact fallback do compare with the end of the input and never read
  padding.

Like `Model/Stage2.lean`, this is an intermediate description, tested against the specification
(`scripts/spec/NumberCheck.lean`), and not part of any specification.
-/

namespace SimdJson.Model.Stage2

open SimdJson.Spec SimdJson.Format SimdJson.Format.Stage2Tables

/-! ## Reading -/

/-- The byte at offset `i` from the buffer address: the input, then the padding. -/
def bufByte (inp : Input) (pad : List UInt8) (i : Nat) : UInt8 :=
  if i < inp.bytes.size then byte inp i else pad.getD (i - inp.bytes.size) 0

/-- Value of a digit byte. -/
def digitVal (b : UInt8) : Nat := b.toNat - 0x30

/-- `e` or `E`. -/
def isExpChar (b : UInt8) : Bool := b == 0x65 || b == 0x45

/-- `+` or `-`. -/
def isSignChar (b : UInt8) : Bool := b == 0x2b || b == 0x2d

/-- How many of the `n` bytes `rd a, rd (a + 1), …` are digits before the first that is not. -/
def digitRun (rd : Nat → UInt8) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if isDigit (rd a) then 1 + digitRun rd (a + 1) n else 0

/-- Decimal value of the `n` digit bytes at `a`. -/
def decVal (rd : Nat → UInt8) (a n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc * 10 + digitVal (rd (a + i))) 0

/-- The sign bit of a double. -/
def signBit (neg : Bool) : Nat := if neg then 2 ^ 63 else 0

/-! ## Stage 4: the exact fallback (`.Lfloat_exact_fallback`) -/

/-- **Exact rounding by long division** (`.Lfb_apply_pow5` to `.Lfb_pack`), on unbounded
    naturals: the bits (sign aside) of the double nearest `n · 10^e` for `n > 0`, `none` if it
    is infinite.

    With `N / D = n · 5^e` (so the value is `N / D · 2^e`): `eb = ⌊log₂ value⌋` from the two bit
    lengths and one comparison; the quantum is `2^exp2`, `exp2 = max (eb - 52) (-1074)`; `N` or
    `D` is shifted so that `N / D = value / 2^exp2 < 2^53`; the quotient is rounded half to even
    on the remainder. (The kernel does this on 44-word integers and gets the quotient by 53
    compare-and-subtract steps; that they are large enough, and that 53 steps suffice, is part
    of the machine-code proof.) -/
def bigRound (n : Nat) (e : Int) : Option Nat :=
  let N := n * 5 ^ e.toNat
  let D := 5 ^ (-e).toNat
  let s : Int := (bitLength N : Int) - (bitLength D : Int)
  let below : Bool := if 0 ≤ s then N < D * 2 ^ s.toNat else N * 2 ^ (-s).toNat < D
  let eb : Int := s + e - (if below then 1 else 0)
  if 1023 < eb then none
  else if eb < -1075 then some 0
  else
    let exp2 : Int := if eb - 52 < -1074 then -1074 else eb - 52
    let k : Int := e - exp2
    let N' := N * 2 ^ k.toNat
    let D' := D * 2 ^ (-k).toNat
    let q0 := N' / D'
    let rem := N' % D'
    let q := if D' < 2 * rem ∨ (2 * rem = D' ∧ q0 % 2 = 1) then q0 + 1 else q0
    if 2 ^ 53 ≤ q then                                    -- carry into bit 53
      (if 2046 < exp2 + 1 + 1075 then none
       else some ((exp2 + 1 + 1075).toNat * 2 ^ 52))
    else if exp2 = -1074 ∧ q < 2 ^ 52 then some q         -- subnormal
    else if 2046 < exp2 + 1075 then none
    else some (q % 2 ^ 52 + (exp2 + 1075).toNat * 2 ^ 52)

/-- The digits of an exponent from position `i` on, as the kernel accumulates them: the value
    stops growing once it reaches `10^15`. Returns the position after the digits and the value. -/
def expDigits (inp : Input) : Nat → Nat → Nat → Nat × Nat
  | 0, i, a => (i, a)
  | fuel + 1, i, a =>
    if i < inp.bytes.size && isDigit (byte inp i) then
      expDigits inp fuel (i + 1) (if a < 10 ^ 15 then a * 10 + digitVal (byte inp i) else a)
    else (i, a)

/-- Integer digits of the fallback's own scan: leading zeros are skipped, the first 768
    significant digits are kept (most significant first), later ones only counted (`fe`) and
    remembered if non-zero (`trunc`). Returns the position after the digits. -/
def fbInt (inp : Input) : Nat → Nat → List Nat → Bool → Int → Nat × List Nat × Bool × Int
  | 0, i, digs, trunc, fe => (i, digs, trunc, fe)
  | fuel + 1, i, digs, trunc, fe =>
    if i < inp.bytes.size && isDigit (byte inp i) then
      let d := digitVal (byte inp i)
      if digs.isEmpty && d == 0 then fbInt inp fuel (i + 1) digs trunc fe
      else if digs.length < 768 then fbInt inp fuel (i + 1) (digs ++ [d]) trunc fe
      else fbInt inp fuel (i + 1) digs (trunc || d != 0) (fe + 1)
    else (i, digs, trunc, fe)

/-- Fraction digits of the fallback's scan. -/
def fbFrac (inp : Input) : Nat → Nat → List Nat → Bool → Int → Nat × List Nat × Bool × Int
  | 0, i, digs, trunc, fe => (i, digs, trunc, fe)
  | fuel + 1, i, digs, trunc, fe =>
    if i < inp.bytes.size && isDigit (byte inp i) then
      let d := digitVal (byte inp i)
      if digs.isEmpty then fbFrac inp fuel (i + 1) (if d == 0 then [] else [d]) trunc (fe - 1)
      else if digs.length < 768 then fbFrac inp fuel (i + 1) (digs ++ [d]) trunc (fe - 1)
      else fbFrac inp fuel (i + 1) digs (trunc || d != 0) fe
    else (i, digs, trunc, fe)

/-- **The fallback's scan of the number at `p`** (up to `.Lfb_parsed`): significant digits,
    whether non-zero digits were dropped, and the decimal exponent of the last kept digit. It
    stops at the end of the input or at the first byte that does not continue a number; it does
    not validate (its callers have). -/
def fbParse (inp : Input) (p : Nat) : List Nat × Bool × Int :=
  let size := inp.bytes.size
  let d0 := if byte inp p == 0x2d then p + 1 else p
  let (i, digs, trunc, fe) := fbInt inp (size - d0) d0 [] false 0
  if size ≤ i then (digs, trunc, fe)
  else
    let (i, digs, trunc, fe) :=
      if byte inp i == 0x2e then fbFrac inp (size - (i + 1)) (i + 1) digs trunc fe
      else (i, digs, trunc, fe)
    if size ≤ i then (digs, trunc, fe)
    else if !isExpChar (byte inp i) then (digs, trunc, fe)
    else if size ≤ i + 1 then (digs, trunc, fe)
    else
      let b1 := byte inp (i + 1)
      let es := if isSignChar b1 then i + 2 else i + 1
      let a := (expDigits inp (size - es) es 0).2
      (digs, trunc, if b1 == 0x2d then fe - a else fe + a)

/-- Drop trailing zero digits (keeping at least one digit), raising the exponent. -/
def fbTrim : Nat → List Nat → Int → List Nat × Int
  | 0, digs, fe => (digs, fe)
  | fuel + 1, digs, fe =>
    if 1 < digs.length && digs.getLast? == some 0 then fbTrim fuel digs.dropLast (fe + 1)
    else (digs, fe)

/-- **The exact fallback** on the number at `p`: the double's bits, `none` if it is infinite
    (the kernel then rejects the document). A dropped non-zero digit is replaced by one sticky
    digit `1` after the 768 kept. -/
def exactFallback (inp : Input) (p : Nat) : Option UInt64 :=
  let sign := signBit (byte inp p == 0x2d)
  let (digs, trunc, fe) := fbParse inp p
  if digs.isEmpty then some (UInt64.ofNat sign)
  else
    let (digs, fe) := if trunc then (digs ++ [1], fe - 1) else (digs, fe)
    let (digs, fe) := fbTrim digs.length digs fe
    let sci : Int := fe + digs.length - 1
    if 309 < sci then none
    else if sci < -325 then some (UInt64.ofNat sign)
    else (bigRound (digs.foldl (fun acc d => acc * 10 + d) 0) fe).map
      (fun bits => UInt64.ofNat (sign + bits))

/-! ## Stage 3, as the callers use it -/

/-- `.Leisel_lemire_fast` for the number at `p` with significand `sig` and exponent `e`: the
    general routine, with the exact fallback behind it. `none`: the document is rejected. -/
def elSlow (inp : Input) (p : Nat) (neg : Bool) (sig : Nat) (e : Int) : Option UInt64 :=
  if sig == 0 then some (UInt64.ofNat (signBit neg))
  else
    match elGeneral sig e with
    | .value bits => some (UInt64.ofNat (signBit neg + bits))
    | .zero => some (UInt64.ofNat (signBit neg))
    | .infinite => none
    | .fallback => exactFallback inp p

/-- The fast parser's conversion (`EISEL_LEMIRE_Q48`): zero, the inline path, or the routine. -/
def elFast (inp : Input) (p : Nat) (neg : Bool) (sig : Nat) (e : Int) : Option UInt64 :=
  if sig == 0 then some (UInt64.ofNat (signBit neg))
  else
    match elInline sig e with
    | some bits => some (UInt64.ofNat (signBit neg + bits))
    | none => elSlow inp p neg sig e

/-! ## Stage 2: the generic parser (`.Lnum_generic`) -/

/-- What the generic parser's scan found. -/
inductive GenScan where
  /-- Not a number, or not followed by a terminator. -/
  | fail
  /-- An integer: its value modulo `2^64`, and whether it reached `2^64`. -/
  | int (sig : Nat) (ovf : Bool)
  /-- A number with a fraction or an exponent: significand, decimal exponent, and the count of
      significant digits, where `20` stands for "more than fit in `sig`". -/
  | float (sig : Nat) (e : Int) (cnt : Nat)
  deriving DecidableEq, Repr

/-- Integer digits from `i` on: the position after them, their value modulo `2^64`, and whether
    it reached `2^64`. -/
def genInt (inp : Input) : Nat → Nat → Nat → Bool → Nat × Nat × Bool
  | 0, i, sig, ovf => (i, sig, ovf)
  | fuel + 1, i, sig, ovf =>
    if i < inp.bytes.size && isDigit (byte inp i) then
      let v := sig * 10 + digitVal (byte inp i)
      genInt inp fuel (i + 1) (v % 2 ^ 64) (ovf || 2 ^ 64 ≤ v)
    else (i, sig, ovf)

/-- Fraction digits from `i` on: up to 19 significant digits go into `sig` (each lowering the
    exponent `fe`); zeros before the first significant digit only lower the exponent; after 19,
    zeros are ignored and a non-zero digit sets the count to `20`. -/
def genFrac (inp : Input) : Nat → Nat → Nat → Int → Nat → Nat × Nat × Int × Nat
  | 0, i, sig, fe, cnt => (i, sig, fe, cnt)
  | fuel + 1, i, sig, fe, cnt =>
    if i < inp.bytes.size && isDigit (byte inp i) then
      let d := digitVal (byte inp i)
      if 19 ≤ cnt then genFrac inp fuel (i + 1) sig fe (if d == 0 then cnt else 20)
      else if cnt == 0 then
        (if d == 0 then genFrac inp fuel (i + 1) sig (fe - 1) 0
         else genFrac inp fuel (i + 1) d (fe - 1) 1)
      else genFrac inp fuel (i + 1) ((sig * 10 + d) % 2 ^ 64) (fe - 1) (cnt + 1)
    else (i, sig, fe, cnt)

/-- `.Lng_checks`: no leading zero before another digit; then the kind of number. `d0` is the
    position of the first integer digit. -/
def genChecks (inp : Input) (d0 : Nat) (isFloat : Bool) (sig : Nat) (ovf : Bool) (fe : Int)
    (cnt : Nat) : GenScan :=
  if byte inp d0 == 0x30 && d0 + 1 < inp.bytes.size && isDigit (byte inp (d0 + 1)) then .fail
  else if isFloat then .float sig fe cnt
  else .int sig ovf

/-- From a non-digit byte at `i` (inside the input) after the integer or fraction digits: an
    optional exponent, then a terminator — or, at the root, the end of the input. -/
def genExpPart (inp : Input) (root : Bool) (d0 : Nat) (isFloat : Bool) (sig : Nat) (ovf : Bool)
    (fe : Int) (cnt : Nat) (i : Nat) : GenScan :=
  let size := inp.bytes.size
  if isExpChar (byte inp i) then
    if size ≤ i + 1 then .fail
    else
      let b1 := byte inp (i + 1)
      let es := if isSignChar b1 then i + 2 else i + 1
      let (j, a) := expDigits inp (size - es) es 0
      let fe' : Int := if b1 == 0x2d then fe - a else fe + a
      if size ≤ j then
        (if !root || j == es then .fail else genChecks inp d0 true sig ovf fe' cnt)
      else if j == es then .fail
      else if !isTerminator (byte inp j) then .fail
      else genChecks inp d0 true sig ovf fe' cnt
  else if !isTerminator (byte inp i) then .fail
  else genChecks inp d0 isFloat sig ovf fe cnt

/-- **The generic parser's scan** of the number at `p`; `root`: the number is the whole
    document, so the end of the input may follow it. -/
def genScan (inp : Input) (p : Nat) (root : Bool) : GenScan :=
  let size := inp.bytes.size
  let d0 := if byte inp p == 0x2d then p + 1 else p
  let (i, sig, ovf) := genInt inp (size - d0) d0 0 false
  if i == d0 then .fail
  else if size ≤ i then (if !root then .fail else genChecks inp d0 false sig ovf 0 0)
  else
    let cnt := if 19 < i - d0 then 20 else if sig == 0 then 0 else i - d0
    if byte inp i == 0x2e then
      let (j, sig, fe, cnt) := genFrac inp (size - (i + 1)) (i + 1) sig 0 cnt
      if size ≤ j then
        (if !root || j == i + 1 then .fail else genChecks inp d0 true sig ovf fe cnt)
      else if j == i + 1 then .fail
      else genExpPart inp root d0 true sig ovf fe cnt j
    else genExpPart inp root d0 false sig ovf 0 cnt i

/-- **The generic parser**: the number at `p` as `simdjson::dom` stores it, `none` if the kernel
    rejects the document. -/
def genericNumber (inp : Input) (p : Nat) (root : Bool) : Option DomNumber :=
  let neg := byte inp p == 0x2d
  match genScan inp p root with
  | .fail => none
  | .int sig ovf =>
    if ovf then none
    else if !neg then some (if sig < 2 ^ 63 then .int sig else .uint sig)
    else if 2 ^ 63 < sig then none
    else some (.int (-(sig : Int)))
  | .float sig e cnt =>
    if 19 < cnt then (exactFallback inp p).map .double
    else if sig == 0 then some (.double (UInt64.ofNat (signBit neg)))
    else if e < -342 then some (.double (UInt64.ofNat (signBit neg)))
    else if 308 < e then none
    else (elSlow inp p neg sig e).map .double

/-! ## Stage 1: the fast parser (macro `NUMBER`) -/

/-- What the fast parser's scan found. `q` is the position of the byte after the number, which
    the scan has checked to be a terminator (`,`, `]`, `}` or whitespace). -/
inductive FastScan where
  /-- Not a number, or not followed by a terminator. -/
  | fail
  /-- Too long for the fast parser: `.Lnum_generic0` decides. -/
  | generic
  /-- An integer of at most 18 digits. -/
  | int (v : Nat) (q : Nat)
  /-- At most 14 digits with `f ≥ 1` of them after the point and no exponent: the value is
      `sig / 10^f`, computed by one floating-point division (both operands are exact). -/
  | clinger (sig f : Nat) (q : Nat)
  /-- Any other number: `sig · 10^e`, converted by `elFast`. -/
  | el (sig : Nat) (e : Int) (q : Nat)
  deriving DecidableEq, Repr

/-- The inline exponent parser (label `6`): `rd x` is `e` or `E`; an optional sign, one to three
    digits, then a terminator. A fourth digit defers to the generic parser. -/
def fastExp (rd : Nat → UInt8) (sig : Nat) (base : Int) (x : Nat) : FastScan :=
  let b1 := rd (x + 1)
  let ds := if isSignChar b1 then x + 2 else x + 1
  if !isDigit (rd ds) then .fail
  else
    let n := if !isDigit (rd (ds + 1)) then 1 else if !isDigit (rd (ds + 2)) then 2 else 3
    if n == 3 && isDigit (rd (ds + 3)) then .generic
    else
      let val := decVal rd ds n
      let e : Int := if b1 == 0x2d then base - val else base + val
      if isTerminator (rd (ds + n)) then .el sig e (ds + n) else .fail

/-- After an integer's digits (label `50`): a terminator, or an exponent. -/
def fastIntTail (rd : Nat → UInt8) (v q : Nat) : FastScan :=
  if isTerminator (rd q) then .int v q
  else if isExpChar (rd q) then fastExp rd v 0 q
  else .fail

/-- After a fraction's digits: a terminator, or an exponent. `long`: more than 14 digits. -/
def fastFracTail (rd : Nat → UInt8) (long : Bool) (sig f q : Nat) : FastScan :=
  if isTerminator (rd q) then (if long then .el sig (-(f : Int)) q else .clinger sig f q)
  else if isExpChar (rd q) then fastExp rd sig (-(f : Int)) q
  else .fail

/-- **The fast parser's scan** of the number at `p`, reading the buffer through `rd`. With `d`
    the position of the first digit, it looks at `rd d … rd (d + 31)` and at most five bytes
    after the mantissa. -/
def fastScan (rd : Nat → UInt8) (p : Nat) : FastScan :=
  let d := if rd p == 0x2d then p + 1 else p
  let il := digitRun rd d 16
  if il == 16 then
    -- 16 or more integer digits (label `91`)
    if rd d == 0x30 then .fail
    else
      let il2 := digitRun rd (d + 16) 16
      if il2 == 16 then .generic
      else if rd (d + 16 + il2) == 0x2e then .generic
      else if 2 < il2 then .generic
      else fastIntTail rd (decVal rd d (16 + il2)) (d + 16 + il2)
  else if il == 0 then .fail
  else if rd d == 0x30 && 1 < il then .fail
  else if rd (d + il) != 0x2e then fastIntTail rd (decVal rd d il) (d + il)
  else
    -- a point after `il ≤ 15` integer digits (label `4`)
    let fl := digitRun rd (d + il + 1) (15 - il)
    if fl == 15 - il then
      -- digits up to byte 15: the fraction ends in bytes 16 .. 31 (label `41`)
      let il2 := digitRun rd (d + 16) 16
      if il2 == 16 then .generic
      else if (if rd d == 0x30 then 21 else 20) < 16 + il2 then .generic
      else
        let f := 16 + il2 - il - 1
        if f == 0 then .fail
        else
          fastFracTail rd true (decVal rd d il * 10 ^ f + decVal rd (d + il + 1) f) f (d + 16 + il2)
    else if fl == 0 then .fail
    else
      fastFracTail rd false (decVal rd d il * 10 ^ fl + decVal rd (d + il + 1) fl) fl
        (d + il + 1 + fl)

/-- The bits (sign aside) of `sig / 10^f` as the fast parser computes it: the double nearest the
    quotient (what an IEEE-754 division of two exactly represented operands returns). -/
def clingerBits (sig f : Nat) : Nat := (nearestBits sig (-(f : Int))).getD 0

/-- Outcome of the fast parser. -/
inductive FastResult where
  /-- The kernel rejects the document. -/
  | fail
  /-- The generic parser decides. -/
  | generic
  /-- The number `d` is appended to the tape; the byte after the number, at `q`, is a
      terminator, and the kernel acts on it (`,` and the handler's own closing bracket without
      reading their index entries). -/
  | emit (d : DomNumber) (q : Nat)
  deriving DecidableEq, Repr

/-- **The fast parser** on the number at `p`. -/
def fastNumber (inp : Input) (rd : Nat → UInt8) (p : Nat) : FastResult :=
  let neg := rd p == 0x2d
  match fastScan rd p with
  | .fail => .fail
  | .generic => .generic
  | .int v q => .emit (.int (if neg then -(v : Int) else v)) q
  | .clinger sig f q => .emit (.double (UInt64.ofNat (signBit neg + clingerBits sig f))) q
  | .el sig e q =>
    match elFast inp p neg sig e with
    | some bits => .emit (.double bits) q
    | none => .fail

/-! ## What is to be proved (pure) -/

/-- The model's verdict on a number at `p`: its value if it is a number `simdjson::dom` can
    represent and a terminator follows (at the root: or the input ends). -/
def numberValue (inp : Input) (p : Nat) (root : Bool) : Option DomNumber :=
  (numberAt inp p).bind (fun (d, q) =>
    if (if root then rootTerminatedAt inp q else terminatedAt inp q) then some d else none)

/-- **Long division rounds correctly.** -/
def BigRoundCorrectStatement : Prop :=
  ∀ (n : Nat) (e : Int), 0 < n → bigRound n e = nearestBits n e

/-- **The exact fallback is exact**: on the text of any JSON number it returns the correctly
    rounded double (in particular, 768 digits and a sticky digit decide the rounding). -/
def ExactFallbackCorrectStatement : Prop :=
  ∀ (inp : Input) (p : Nat) (n : JsonNumber) (rest : List UInt8),
    p < inp.bytes.size → inp.bytes.size < 2 ^ 31 →
    parseNumber (numberRun inp (inp.bytes.size - p) p) = some (n, rest) →
    exactFallback inp p = decimalToBinary64 n.negative n.mantissa n.exponent

/-- **The generic parser computes the model's number rule.** -/
def GenericNumberCorrectStatement : Prop :=
  ∀ (inp : Input) (p : Nat) (root : Bool),
    p < inp.bytes.size → inp.bytes.size < 2 ^ 31 →
    genericNumber inp p root = numberValue inp p root

/-- **The fast parser agrees with the model's number rule**, whatever the padding holds.

    * If it rejects, the model has no (terminated) number at `p`.
    * If it emits `d` with the following byte at `q` inside the input, the model's number at `p`
      is `d`, it ends at `q`, and a terminator is there.
    * If it emits with `q` at or past the end of the input — it took padding for part of the
      number — the model has no terminated number at `p`.

    In the last two cases every input byte from `p` up to `q` is a scalar byte (so Stage 1 put
    no index entry strictly between `p` and `q`), and `q` is at most 27 bytes after `p`. -/
def FastNumberCorrectStatement : Prop :=
  ∀ (inp : Input) (pad : List UInt8) (p : Nat),
    p < inp.bytes.size → inp.bytes.size < 2 ^ 31 → pad.length = 64 →
    match fastNumber inp (bufByte inp pad) p with
    | .generic => True
    | .fail => numberValue inp p false = none
    | .emit d q =>
      p < q ∧ q ≤ p + 27 ∧
      (∀ i, p ≤ i → i < q → i < inp.bytes.size → isScalarByte (byte inp i) = true) ∧
      (q < inp.bytes.size → numberAt inp p = some (d, q) ∧ terminatedAt inp q = true) ∧
      (inp.bytes.size ≤ q → numberValue inp p false = none)

/-- **No index entry inside a scalar** (to be proved; pure, from the definition of
    `stage1IndexGlobal`; companion of `IndexAfterScalarStatement`). If index entry `j` starts a
    run of scalar bytes extending to position `t`, the next index entry, if any, is at or after
    `t`. With `t` the end of the input: entry `j` is the last one. -/
def IndexScalarRunStatement : Prop :=
  ∀ input : ByteArray,
    let idx := (stage1IndexGlobal input).indices
    ∀ (j : Nat) (hj : j < idx.size) (t : Nat), t ≤ input.size →
      (∀ i, idx[j] ≤ i → i < t → isScalarByte (input.data.getD i 0) = true) →
      ∀ (hj' : j + 1 < idx.size), t ≤ idx[j + 1]

end SimdJson.Model.Stage2
