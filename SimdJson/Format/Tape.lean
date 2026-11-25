import SimdJson.Spec.Json

/-!
# The tape: how Stage 2 hands back its answer

**This file is not part of the specification of JSON.** What a JSON text means is defined once,
in `SimdJson.Spec.Json`, by `parseJson : ByteArray → Option Json`, which knows nothing about
tapes, indices or kernels.

But a machine-code routine cannot return a Lean `Json` value: it leaves 64-bit words in memory.
So the correctness theorem has to say how to read those words, just as the Stage 1 theorem says
its output buffer holds the structural indices as 32-bit integers. This file is that reading
rule, in two parts:

* **What the value becomes** (`DomValue`, `toDom`). The kernel produces exactly the document of
  `simdjson::dom`, which does not keep numbers as written: a number spelled as a bare integer
  (`JsonNumber.integral`) becomes a 64-bit integer and any other number a binary64 `double`.
  `toDom` states that conversion mathematically (exact integer ranges, IEEE-754
  round-to-nearest-even on the exact decimal value), and says which JSON texts the conversion
  refuses (integers outside the 64-bit ranges, numbers that round to infinity).
* **Where the value is** (`TapeImage`, `decodeTape`). How the words and the string buffer the
  kernel writes are read back as a `DomValue`.

The Stage 2 theorem (`Stage2Correct` at the end of this file) is then

  *the kernel returns a positive word count exactly when `(parseJson input).bind toDom` is
  `some v`, and then its output holds `v`; otherwise it returns `-1`.*

Anyone relying on the theorem needs `parseJson` (what was promised) and this file (what the
answer looks like). A different kernel with a different output layout would keep the first and
replace the second.

Everything here is executable and total; `scripts/spec/TapeFormatCheck.lean` runs it against
the kernel's actual output (`scripts/spec/check_json_spec.py tape …`), and checks the number
conversion against an independent correctly-rounding implementation.

## Tape format

Every word carries a tag in its top byte (an ASCII character) and a 56-bit payload below it.
`n` is the number of tape words.

| tag            | words | payload / second word                                              |
|----------------|-------|--------------------------------------------------------------------|
| `r`            | 1     | first word: payload `n`; last word (index `n-1`): payload `0`      |
| `[` `{`        | 1     | open: `(min(count, 0xffffff) << 32) | (close_idx + 1)`             |
| `]` `}`        | 1     | close: payload `open_idx`                                           |
| `"`            | 1     | string: payload `off`; `strbuf[off, off+4)` = `len` (u32, LE), then the `len` bytes, then `0x00` |
| `l`            | 2     | integer; payload `0`; second word = its value as a signed 64-bit integer |
| `u`            | 2     | integer `> INT64_MAX`; payload `0`; second word = its value as an unsigned 64-bit integer |
| `d`            | 2     | `double`; payload `0`; second word = its IEEE-754 binary64 bits (finite) |
| `t` `f` `n`    | 1     | `true`, `false`, `null`; payload `0`                                |

`count` is the number of elements of an array, or of members of an object. Inside an array the
elements follow the open word one after another up to the close word; inside an object keys
(string entries) and values alternate. The whole tape is `r`, one value, `r`.

The decoder is strict: open and close words must point at each other, counts must be the real
counts (saturated at `0xffffff`), entries must tile the tape exactly, unused payloads must be
zero, string references must lie inside the string buffer with their terminating zero present,
`u` must hold a value above `INT64_MAX` and `d` a finite double. A tape that decodes is
therefore well-formed, so "the output holds the value" also says the tape can be walked safely.
The string buffer may be longer than what the strings use (the kernel's capacity is
`3 * len + 64` bytes); bytes no string entry points at are not read.
-/

namespace SimdJson.Format

open SimdJson.Spec

/-! ## What a value becomes -/

/-- A number as it is stored on the tape. Every number the kernel writes has exactly one
    representation: the three ranges are disjoint, and a `double` is a bit pattern.
    * `int v`: tag `l`, `-2^63 ≤ v < 2^63`;
    * `uint v`: tag `u`, `2^63 ≤ v < 2^64` (integers above `INT64_MAX`);
    * `double bits`: tag `d`, the IEEE-754 binary64 bit pattern of a finite value (negative
      zero is `0x8000000000000000`, distinct from `+0.0`). -/
inductive DomNumber where
  | int (value : Int)
  | uint (value : Nat)
  | double (bits : UInt64)
  deriving DecidableEq, Repr

/-- A JSON value as `simdjson::dom` represents it: like `Json`, but with `DomNumber` leaves.
    Strings and keys are UTF-8 bytes after escape decoding; object members keep their order and
    duplicates. -/
inductive DomValue where
  | null
  | bool (value : Bool)
  | number (value : DomNumber)
  | string (utf8 : List UInt8)
  | array (elements : List DomValue)
  | object (members : List (List UInt8 × DomValue))
  deriving Repr

instance : Inhabited DomValue := ⟨.null⟩

/-! ### Binary64 rounding, by exact rational arithmetic

A finite binary64 value is `s · 2^k` with integers `0 ≤ s < 2^53` and `k ≥ -1074`. It is normal
when `s ≥ 2^52` and then its bit pattern is
`(k + 1075) << 52 | (s - 2^52)` = `(k + 1074) · 2^52 + s`; it is subnormal (or zero) when
`k = -1074` and `s < 2^52`, and then its bit pattern is `s` = `(k + 1074) · 2^52 + s`. So in all
cases **bits = (k + 1074) · 2^52 + s** (the sign bit aside), and the bit patterns
`≥ 0x7ff · 2^52` are infinities and NaNs. -/

/-- `a / b` rounded to the nearest integer, ties to even (`b > 0`). -/
def roundHalfEven (a b : Nat) : Nat :=
  let q := a / b
  let r := a % b
  if 2 * r < b then q
  else if 2 * r > b then q + 1
  else if q % 2 == 0 then q else q + 1

/-- `a / b ≥ 2^l` (for `b > 0`), by integer arithmetic. -/
def atLeastTwoPow (a b : Nat) (l : Int) : Bool :=
  if 0 ≤ l then a ≥ b * 2 ^ l.toNat else a * 2 ^ (-l).toNat ≥ b

/-- `⌊log₂ (a / b)⌋` for `a, b > 0`. With `l = log₂ a - log₂ b` (integer logarithms),
    `2^(l-1) < a / b < 2^(l+1)`, so the answer is `l` or `l - 1`. -/
def floorLog2 (a b : Nat) : Int :=
  let l : Int := (Nat.log2 a : Int) - (Nat.log2 b : Int)
  if atLeastTwoPow a b l then l else l - 1

/-- The binary64 bit pattern (sign bit clear) of the positive rational `a / b` rounded to nearest,
    ties to even; `none` if it rounds to infinity. The quantum is `2^k` with
    `k = max(⌊log₂(a/b)⌋ - 52, -1074)`, so `s` is `a / b` rounded to a multiple of `2^k`: at
    most `2^53` (and `s = 2^53` carries into the next binade, which the uniform bit formula
    above handles: `(k + 1074) · 2^52 + 2^53 = (k + 1 + 1074) · 2^52 + 2^52`). -/
def binary64Bits (a b : Nat) : Option Nat :=
  let k : Int := max (floorLog2 a b - 52) (-1074)
  let s := roundHalfEven (a * 2 ^ (-k).toNat) (b * 2 ^ k.toNat)
  let bits := (k + 1074).toNat * 2 ^ 52 + s
  if bits < 0x7ff * 2 ^ 52 then some bits else none

/-- **The double nearest the decimal `(-1)^negative · mantissa · 10^exponent`**
    (IEEE-754 round-to-nearest, ties-to-even), as a bit pattern; the sign bit is kept for zero
    and for values that round to zero. `none` if the value rounds to infinity. -/
def decimalToBinary64 (negative : Bool) (mantissa : Nat) (exponent : Int) : Option UInt64 :=
  let sign : Nat := if negative then 2 ^ 63 else 0
  if mantissa == 0 then some (UInt64.ofNat sign)
  else
    (binary64Bits (mantissa * 10 ^ exponent.toNat) (10 ^ (-exponent).toNat)).map
      (fun bits => UInt64.ofNat (sign + bits))

/-- `decimalToBinary64` for *running* (tests, `#eval`), never for proving: the definition above
    computes `10^|exponent|`, which is hopeless for `1e-99999999999`. With `D` the number of
    digits of the non-zero mantissa (`10^(D-1) ≤ mantissa < 10^D`), a value with
    `exponent + D - 1 ≥ 309` is `≥ 10^309 > DBL_MAX` and rounds to infinity, and one with
    `exponent + D ≤ -324` is `< 10^-324 < 2^-1075` and rounds to zero; otherwise
    `|exponent| ≤ 324 + D` and the definition is cheap. The compiler substitutes this function
    (`implemented_by`); Lean's kernel, and hence every theorem, sees only the definition above.
    `scripts/spec/TapeFormatCheck.lean` checks the two against each other. -/
def decimalToBinary64Exec (negative : Bool) (mantissa : Nat) (exponent : Int) : Option UInt64 :=
  let sign : Nat := if negative then 2 ^ 63 else 0
  let d : Int := (Nat.toDigits 10 mantissa).length
  if mantissa == 0 then some (UInt64.ofNat sign)
  else if exponent + d - 1 ≥ 309 then none
  else if exponent + d ≤ -324 then some (UInt64.ofNat sign)
  else
    (binary64Bits (mantissa * 10 ^ exponent.toNat) (10 ^ (-exponent).toNat)).map
      (fun bits => UInt64.ofNat (sign + bits))

attribute [implemented_by decimalToBinary64Exec] decimalToBinary64

/-- **The number conversion of `simdjson::dom`.**
    * A number spelled as a bare integer (`n.integral`: no fraction, no exponent) is a 64-bit
      integer: `l` if it lies in `[-2^63, 2^63)` (so `-0` is the integer `0`), `u` if it lies in
      `[2^63, 2^64)`, and otherwise the document is refused. Out-of-range integers are *not*
      converted to `double`.
    * Any other number is the nearest `double` (`decimalToBinary64`); the document is refused if
      that is infinite. -/
def toDomNumber (n : JsonNumber) : Option DomNumber :=
  if n.integral then
    if n.negative then
      if n.mantissa ≤ 2 ^ 63 then some (.int (-(n.mantissa : Int))) else none
    else if n.mantissa < 2 ^ 63 then some (.int n.mantissa)
    else if n.mantissa < 2 ^ 64 then some (.uint n.mantissa)
    else none
  else (decimalToBinary64 n.negative n.mantissa n.exponent).map .double

mutual
/-- A JSON value with every number converted by `number`, or `none` if `number` refuses one of
    them. Everything except numbers is carried over unchanged. (`toDom` is this with
    `toDomNumber`; the parameter exists so that tests can substitute an equal but faster
    conversion.) -/
def toDomWith (number : JsonNumber → Option DomNumber) : Json → Option DomValue
  | .null => some .null
  | .bool b => some (.bool b)
  | .number n => (number n).map .number
  | .string s => some (.string s)
  | .array vs => (toDomElements number vs).map .array
  | .object ms => (toDomMembers number ms).map .object
/-- `toDomWith` on every array element. -/
def toDomElements (number : JsonNumber → Option DomNumber) : List Json → Option (List DomValue)
  | [] => some []
  | v :: vs =>
    match toDomWith number v, toDomElements number vs with
    | some d, some ds => some (d :: ds)
    | _, _ => none
/-- `toDomWith` on every member value. -/
def toDomMembers (number : JsonNumber → Option DomNumber) :
    List (List UInt8 × Json) → Option (List (List UInt8 × DomValue))
  | [] => some []
  | (k, v) :: ms =>
    match toDomWith number v, toDomMembers number ms with
    | some d, some ds => some ((k, d) :: ds)
    | _, _ => none
end

/-- **A JSON value as the kernel represents it**, or `none` if a number in it is out of range
    (`toDomNumber`). -/
def toDom : Json → Option DomValue := toDomWith toDomNumber

/-! ## Where the value is: the tape -/

/-- The kernel's output: the tape words and the string buffer they point into. -/
structure TapeImage where
  /-- The tape words, in order (exactly the number the kernel returned). -/
  words : Array UInt64
  /-- The string buffer (its whole capacity may be given; unreferenced bytes are ignored). -/
  strbuf : ByteArray

namespace Tape

/-- The tag: the top byte of a tape word. -/
def tag (w : UInt64) : UInt8 := (w >>> 56).toUInt8

/-- The payload: the low 56 bits of a tape word. -/
def payload (w : UInt64) : Nat := w.toNat % 2 ^ 56

/-- The word with tag `t` and payload `p` (`p < 2^56`). -/
def word (t : UInt8) (p : Nat) : UInt64 := UInt64.ofNat (t.toNat * 2 ^ 56 + p)

def tagRoot : UInt8 := 0x72          -- 'r'
def tagArrayOpen : UInt8 := 0x5b     -- '['
def tagArrayClose : UInt8 := 0x5d    -- ']'
def tagObjectOpen : UInt8 := 0x7b    -- '{'
def tagObjectClose : UInt8 := 0x7d   -- '}'
def tagString : UInt8 := 0x22        -- '"'
def tagInt : UInt8 := 0x6c           -- 'l'
def tagUInt : UInt8 := 0x75          -- 'u'
def tagDouble : UInt8 := 0x64        -- 'd'
def tagTrue : UInt8 := 0x74          -- 't'
def tagFalse : UInt8 := 0x66         -- 'f'
def tagNull : UInt8 := 0x6e          -- 'n'

/-- Counts on open words saturate here. -/
def maxCount : Nat := 0xffffff

/-- The open word of a container at tape index `i` with `count` children whose close word is at
    index `close`. -/
def openWord (t : UInt8) (count close : Nat) : UInt64 :=
  word t (min count maxCount * 2 ^ 32 + (close + 1))

/-- Byte `k` of the string buffer. -/
def byte (t : TapeImage) (k : Nat) : Option Nat := (t.strbuf.data[k]?).map (·.toNat)

/-- The string entry at tape index `i`: its bytes. `none` unless the word is `"` with payload
    `off`, `strbuf[off, off+4)` holds a little-endian `len`, and `strbuf[off+4+len]` (inside the
    buffer) is `0`. -/
def decodeString (t : TapeImage) (i : Nat) : Option (List UInt8) :=
  match t.words[i]? with
  | none => none
  | some w =>
    if tag w != tagString then none
    else
      let off := payload w
      match byte t off, byte t (off + 1), byte t (off + 2), byte t (off + 3) with
      | some b0, some b1, some b2, some b3 =>
        let len := b0 + 2 ^ 8 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3
        if byte t (off + 4 + len) == some 0 then
          some (t.strbuf.data.extract (off + 4) (off + 4 + len)).toList
        else none
      | _, _, _, _ => none

/-- The value of a signed 64-bit word. -/
def signed (v : UInt64) : Int := if v.toNat < 2 ^ 63 then v.toNat else (v.toNat : Int) - 2 ^ 64

/-- The two-word number entry whose first word is `w` and second word is `v`. -/
def decodeNumber (w v : UInt64) : Option DomNumber :=
  if w == word tagInt 0 then some (.int (signed v))
  else if w == word tagUInt 0 then
    if 2 ^ 63 ≤ v.toNat then some (.uint v.toNat) else none
  else if w == word tagDouble 0 then
    if (v.toNat / 2 ^ 52) % 2 ^ 11 != 0x7ff then some (.double v) else none
  else none

/-- For an open word at index `i` with tag `openTag`: the index of its close word, which must
    carry `closeTag` and point back at `i`; and the count recorded in the open word. -/
def matchingClose (t : TapeImage) (i : Nat) (w : UInt64) (closeTag : UInt8) :
    Option (Nat × Nat) :=
  let p := payload w
  let close := p % 2 ^ 32 - 1
  if i < close && t.words[close]? == some (word closeTag i) then some (close, p / 2 ^ 32)
  else none

mutual
/-- The value whose entry starts at tape index `i`, and the index after it. `fuel` bounds the
    recursion (see `decodeTape`). -/
def decodeValue (t : TapeImage) : Nat → Nat → Option (DomValue × Nat)
  | 0, _ => none
  | fuel + 1, i =>
    match t.words[i]? with
    | none => none
    | some w =>
      if tag w == tagArrayOpen then
        match matchingClose t i w tagArrayClose with
        | none => none
        | some (close, count) =>
          match decodeElements t fuel (i + 1) close with
          | some vs =>
            if count == min vs.length maxCount then some (.array vs, close + 1) else none
          | none => none
      else if tag w == tagObjectOpen then
        match matchingClose t i w tagObjectClose with
        | none => none
        | some (close, count) =>
          match decodeMembers t fuel (i + 1) close with
          | some ms =>
            if count == min ms.length maxCount then some (.object ms, close + 1) else none
          | none => none
      else if tag w == tagString then
        (decodeString t i).map (fun s => (.string s, i + 1))
      else if w == word tagTrue 0 then some (.bool true, i + 1)
      else if w == word tagFalse 0 then some (.bool false, i + 1)
      else if w == word tagNull 0 then some (.null, i + 1)
      else
        match t.words[i + 1]? with
        | none => none
        | some v => (decodeNumber w v).map (fun n => (.number n, i + 2))

/-- The array elements laid out from index `i` up to exactly `close`. -/
def decodeElements (t : TapeImage) : Nat → Nat → Nat → Option (List DomValue)
  | 0, _, _ => none
  | fuel + 1, i, close =>
    if i == close then some []
    else
      match decodeValue t fuel i with
      | none => none
      | some (v, next) =>
        if next ≤ close then (decodeElements t fuel next close).map (v :: ·) else none

/-- The object members (key entry, then value) laid out from index `i` up to exactly `close`. -/
def decodeMembers (t : TapeImage) : Nat → Nat → Nat → Option (List (List UInt8 × DomValue))
  | 0, _, _ => none
  | fuel + 1, i, close =>
    if i == close then some []
    else
      match decodeString t i with
      | none => none
      | some key =>
        match decodeValue t fuel (i + 1) with
        | none => none
        | some (v, next) =>
          if next ≤ close then (decodeMembers t fuel next close).map ((key, v) :: ·) else none
end

end Tape

/-- **How to read a tape.** The tape is `r`, one value, `r`, where the first `r` word holds the
    number of words and the last holds `0`; the result is that value. `none` if the tape is
    malformed. (The fuel `2 * n + 2` is enough for any tape of `n` words: along any chain of
    nested calls the tape index grows by at least one every two calls.) -/
def decodeTape (t : TapeImage) : Option DomValue :=
  let n := t.words.size
  if n < 3 then none
  else if t.words[0]? == some (Tape.word Tape.tagRoot n) &&
          t.words[n - 1]? == some (Tape.word Tape.tagRoot 0) then
    match Tape.decodeValue t (2 * n + 2) 1 with
    | some (value, next) => if next == n - 1 then some value else none
    | none => none
  else none

/-- The tape image `t` holds the value `value`. -/
def TapeImage.Holds (t : TapeImage) (value : DomValue) : Prop := decodeTape t = some value

/-- **The Stage 2 contract**, for one call of the kernel on `input`: `ret` is the value returned
    in `x0` (as a signed 64-bit integer) and `output n` is the image formed by the first `n`
    words of the tape buffer and the string buffer after the call.

    If `input` is a JSON text whose value the kernel can represent, it returns the number of
    tape words, and those words (with the string buffer) hold that value; otherwise it returns
    `-1`. Preconditions (buffer sizes, padding, Stage 1's output as input, size limits) belong to
    the theorem, not to this statement. -/
def Stage2Correct (input : ByteArray) (ret : Int) (output : Nat → TapeImage) : Prop :=
  match (parseJson input).bind toDom with
  | some v => ∃ n : Nat, ret = n ∧ (output n).Holds v
  | none => ret = -1

end SimdJson.Format
