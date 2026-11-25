import SimdJson.Model.Stage2Number
/-!
Test driver for the kernel's number parsing as transcribed in `SimdJson/Model/Stage2Number.lean`:
do the statements at the end of that file hold on generated numbers?

  lake env lean --run scripts/spec/NumberCheck.lean [N] [SEED]

For `N` rounds (default 2000) it generates number-like texts from several families (short and
long integers, values around `2^63` and `2^64`, fractions, exponents of every size, leading
zeros, malformed numbers, exact midpoints between adjacent doubles written out in full — up to
about 770 digits — and their neighbours, numbers of more than 768 significant digits, subnormals
and overflow), puts each in a container (`[` number tail) and at the root, cuts some short so
that the number runs to the last byte of the input, appends each of several paddings (spaces,
digits, `e5,`, `.5]`, random number characters, random bytes) and checks, as booleans,

* `FastNumberCorrectStatement` (fast parser, with that padding),
* `GenericNumberCorrectStatement` (in a container and at the root),
* `ExactFallbackCorrectStatement` (whenever the text is a JSON number), and
* `BigRoundCorrectStatement` on separate random `(n, e)`.

Prints counts per outcome and every counterexample.
-/
open SimdJson.Spec SimdJson.Format SimdJson.Model.Stage2

abbrev Gen := StateM Nat

def rnd (n : Nat) : Gen Nat := do
  let s ← get
  let s := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  set s
  pure ((s / 2 ^ 16) % (max n 1))

def digitsStr (len : Nat) (noLeadingZero : Bool) : Gen String := do
  let mut out := ""
  for i in [:len] do
    let d ← rnd 10
    let alt ← rnd 9
    let d := if i == 0 && noLeadingZero && d == 0 then 1 + alt else d
    out := out.push (Char.ofNat (0x30 + d))
  pure out

def pick (xs : Array String) : Gen String := do
  pure (xs[(← rnd xs.size)]!)

/-- The exact decimal expansion of a midpoint between two adjacent doubles (or of a neighbour of
    it): `(2m + 1) · 2^(e - 1)` with `2^52 ≤ m < 2^53`. -/
def midpoint : Gen String := do
  let m := 2 ^ 52 + (← rnd (2 ^ 48)) * 16 + (← rnd 16)
  let e2 : Int := (← rnd 2100 : Nat) - 1075          -- exponent of the odd numerator's unit
  let odd := 2 * m + 1
  let (digits, exp10) : String × Int :=
    if e2 ≥ 0 then (toString (odd * 2 ^ e2.toNat), 0)
    else (toString (odd * 5 ^ (-e2).toNat), e2)
  -- variants: exact, last digit ±1, extra digits
  let v ← rnd 6
  let digits :=
    match v with
    | 1 => digits ++ "1"
    | 2 => digits ++ "0000000000000000000000000000000000000001"
    | 3 => toString (digits.toNat! + 1)
    | 4 => toString (digits.toNat! - 1)
    | _ => digits
  let exp10 := if v == 1 then exp10 - 1 else if v == 2 then exp10 - 40 else exp10
  -- write as d.ddd e X or as plain digits with exponent
  if (← rnd 2) == 0 then pure s!"{digits}e{exp10}"
  else
    let k := 1 + (← rnd (min digits.length 20))
    let head := (digits.take k).toString
    let tail := (digits.drop k).toString
    if tail.isEmpty then pure s!"{head}e{exp10}"
    else pure s!"{head}.{tail}e{exp10 + (digits.length - k : Nat)}"

def numberText : Gen String := do
  let sign ← pick #["", "", "-"]
  let family ← rnd 16
  let body ←
    match family with
    | 0 => digitsStr (1 + (← rnd 22)) true
    | 1 => digitsStr (1 + (← rnd 40)) ((← rnd 8) != 0)
    | 2 => pure (toString (2 ^ 63 + (← rnd 5) - 2))
    | 3 => pure (toString (2 ^ 64 + (← rnd 5) - 2))
    | 4 => do
      let a ← digitsStr (1 + (← rnd 18)) ((← rnd 8) != 0)
      let b ← digitsStr (← rnd 24) false
      pure s!"{a}.{b}"
    | 5 => do
      let b ← digitsStr (1 + (← rnd 30)) false
      pure s!"0.{b}"
    | 6 => do
      let a ← digitsStr (1 + (← rnd 20)) true
      let es ← pick #["", "+", "-"]
      let ed ← digitsStr (← rnd 5) false
      let e ← pick #["e", "E"]
      pure s!"{a}{e}{es}{ed}"
    | 7 => do
      let a ← digitsStr (1 + (← rnd 17)) true
      let b ← digitsStr (1 + (← rnd 20)) false
      let es ← pick #["", "+", "-"]
      let ed ← digitsStr (1 + (← rnd 4)) false
      pure s!"{a}.{b}e{es}{ed}"
    | 8 => midpoint
    | 9 => midpoint
    | 10 => do
      -- more than 768 significant digits
      let a ← digitsStr (700 + (← rnd 200)) true
      let b ← digitsStr (← rnd 200) false
      let ed := (← rnd 700 : Nat)
      let es ← pick #["", "-"]
      pure s!"{a}.{b}e{es}{ed}"
    | 11 => do
      -- subnormals and the edge of zero
      let a ← digitsStr (1 + (← rnd 19)) true
      pure s!"{a}e-{300 + (← rnd 50)}"
    | 12 => do
      -- the edge of infinity
      let a ← digitsStr (1 + (← rnd 19)) true
      pure s!"{a}e{285 + (← rnd 30)}"
    | 13 => do
      -- huge exponents
      let a ← digitsStr (1 + (← rnd 5)) true
      let ed ← digitsStr (10 + (← rnd 20)) false
      let es ← pick #["", "-"]
      pure s!"{a}e{es}{ed}"
    | 14 => do
      -- zeros in odd places
      let z := String.ofList (List.replicate (← rnd 30) '0')
      let a ← digitsStr (← rnd 20) false
      let t ← pick #["", "e0", "e-5", "e400", "e-400"]
      pure s!"0.{z}{a}{t}"
    | _ => do
      -- malformed
      pick #["", ".", ".5", "1.", "1.e5", "1e", "1e+", "1e-", "01", "00", "0x1", "1..2", "1e5.3",
        "1.5e", "--1", "+1", "1-2", "1e5e5", "0.0.0", "-", "1.0e+", "9e99999", "1E", "e5", "0e", "0.e1"]
  pure (sign ++ body)

def padOf (kind : Nat) : Gen (List UInt8) := do
  let mut out : List UInt8 := []
  for i in [:64] do
    let b : UInt8 ←
      match kind with
      | 0 => pure 0x20
      | 1 => pure 0x30
      | 2 => pure 0x39
      | 3 => pure ("e5,1]".toUTF8.get! (i % 5))
      | 4 => pure (".5]".toUTF8.get! (i % 3))
      | 5 => pure ("5,".toUTF8.get! (i % 2))
      | 6 => pure ("0123456789.eE+-,] }".toUTF8.get! (← rnd 19))
      | 7 => pure ("1234567890123456789012345.6e-7,".toUTF8.get! (i % 31))
      | _ => pure (UInt8.ofNat (← rnd 256))
    out := out ++ [b]
  pure out

def fastOk (inp : Input) (pad : List UInt8) (p : Nat) : Bool × Nat :=
  match fastNumber inp (bufByte inp pad) p with
  | .generic => (true, 0)
  | .fail => (numberValue inp p false == none, 1)
  | .emit d q =>
    (p < q && q ≤ p + 27 &&
      (List.range (q - p)).all (fun k => inp.bytes.size ≤ p + k || isScalarByte (byte inp (p + k))) &&
      (if q < inp.bytes.size then numberAt inp p == some (d, q) && terminatedAt inp q
       else numberValue inp p false == none),
     if q < inp.bytes.size then 2 else 3)

def main (args : List String) : IO Unit := do
  let n := ((args.head?).bind String.toNat?).getD 2000
  let seed0 := (((args.drop 1).head?).bind String.toNat?).getD 1
  let mut seed := seed0
  let mut bad := 0
  let mut fastCount := #[0, 0, 0, 0]       -- generic, fail, emit inside, emit past the end
  let mut genSome := 0
  let mut genNone := 0
  let mut fbChecked := 0
  let mut bigChecked := 0
  let tails := #[",1]", "]", "}", " ]", "\n]", "\t,", "", "", "x", "e", ".", "-", "5", ",", "e5]", ".5,", "\"", ":"]
  for _ in [:n] do
    let ((text, tail), s) := (do let t ← numberText; let tl ← pick tails; pure (t, tl)).run seed
    seed := s
    for root in [false, true] do
      let doc := if root then text ++ (if tail == ",1]" then "" else tail) else "[" ++ text ++ tail
      let p := if root then 0 else 1
      let bytes := doc.toUTF8.data
      if p < bytes.size then
        let inp : Input := { bytes := bytes, idx := #[] }
        -- generic parser
        let g := genericNumber inp p root
        if g.isSome then genSome := genSome + 1 else genNone := genNone + 1
        if g != numberValue inp p root then
          bad := bad + 1
          if bad ≤ 30 then IO.println s!"GENERIC WRONG root={root} doc={doc.take 120}: got {repr g} want {repr (numberValue inp p root)}"
        -- exact fallback
        match parseNumber (numberRun inp (bytes.size - p) p) with
        | some (num, _) =>
          fbChecked := fbChecked + 1
          let want := decimalToBinary64 num.negative num.mantissa num.exponent
          if exactFallback inp p != want then
            bad := bad + 1
            if bad ≤ 30 then IO.println s!"FALLBACK WRONG doc={doc.take 120}: got {exactFallback inp p} want {want}"
        | none => pure ()
        -- fast parser, under every padding
        for kind in [:9] do
          let (pad, s) := (padOf kind).run seed
          seed := s
          let (ok, cls) := fastOk inp pad p
          fastCount := fastCount.modify cls (· + 1)
          if !ok then
            bad := bad + 1
            if bad ≤ 30 then IO.println s!"FAST WRONG doc={doc.take 120} padkind={kind}: {repr (fastNumber inp (bufByte inp pad) p)} vs {repr (numberAt inp p)}"
    -- long division on its own
    for _ in [:4] do
      let ((sig, e), s) := (do
        let len ← rnd 40
        let d ← digitsStr (1 + len) true
        let e ← rnd 800
        pure (d.toNat!, (e : Int) - 400)).run seed
      seed := s
      bigChecked := bigChecked + 1
      if bigRound sig e != nearestBits sig e then
        bad := bad + 1
        if bad ≤ 30 then IO.println s!"BIGROUND WRONG n={sig} e={e}: got {bigRound sig e} want {nearestBits sig e}"
  IO.println s!"NumberCheck seed {seed0}: fast generic/fail/emit/emit-past-end = {fastCount}; generic some/none = {genSome}/{genNone}; fallback checked {fbChecked}; bigRound checked {bigChecked}; {bad} WRONG"
