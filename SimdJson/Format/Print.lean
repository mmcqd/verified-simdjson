import SimdJson.Format.Tape
import SimdJson.Spec.Grammar

/-!
# A small JSON printer

`printJson v` writes the `simdjson::dom` value `v` as a JSON text, in the most direct way: no
whitespace, every number in full, the fewest escapes. It exists to state a round trip: printing
a value and running the parser on the text gives the value back (`Exe/Headline.lean`).

* Integers are printed in decimal.
* A double is printed *exactly*: a finite double is `s · 2^k` for integers `s` and `k`, which is
  the integer `s · 2^k` when `k ≥ 0` and `s · 5^(-k) · 10^k` when `k < 0`; it is printed as that
  integer followed by `e0` or `e-…`. (Long — up to 767 digits — but obviously equal to the
  double, and the exponent marks the number as not an integer.)
* In strings, `"` and `\` get a backslash and control characters become `\u00XX`; everything
  else is copied.

`DomValue.WellFormed` says which values are the image of some text, hence can be printed and
read back: integers in the range of their tag, finite doubles, UTF-8 strings.
-/

namespace SimdJson.Format

open SimdJson.Spec

/-- The decimal digits of `n`, most significant first (`0` is `"0"`). -/
def natDigits (n : Nat) : List UInt8 :=
  if n < 10 then [UInt8.ofNat (0x30 + n)]
  else natDigits (n / 10) ++ [UInt8.ofNat (0x30 + n % 10)]
decreasing_by omega

/-- One lower-case hexadecimal digit. -/
def hexDigitChar (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (0x30 + n) else UInt8.ofNat (0x61 + (n - 10))

/-- One byte of a string, as it is written between the quotation marks. -/
def printByte (b : UInt8) : List UInt8 :=
  if b = 0x22 then [0x5C, 0x22]                -- \"
  else if b = 0x5C then [0x5C, 0x5C]           -- \\
  else if b < 0x20 then                        -- \u00XX
    [0x5C, 0x75, 0x30, 0x30, hexDigitChar (b.toNat / 16), hexDigitChar (b.toNat % 16)]
  else [b]

/-- A string, with its quotation marks. -/
def printString (s : List UInt8) : List UInt8 := 0x22 :: (s.flatMap printByte ++ [0x22])

/-- A finite double, exactly. With exponent field `e` and fraction field `f`, the magnitude is
    `s · 2^k` where `(s, k) = (f, -1074)` if `e = 0` and `(2^52 + f, e - 1075)` otherwise. -/
def printDouble (bits : UInt64) : List UInt8 :=
  let b : Nat := bits.toNat
  let e : Nat := b / 2 ^ 52 % 2 ^ 11
  let f : Nat := b % 2 ^ 52
  let s : Nat := if e = 0 then f else 2 ^ 52 + f
  let k : Int := if e = 0 then -1074 else (e : Int) - 1075
  (if b / 2 ^ 63 = 1 then [0x2D] else []) ++
    (if 0 ≤ k then natDigits (s * 2 ^ k.toNat) ++ [0x65, 0x30]                    -- …e0
     else natDigits (s * 5 ^ (-k).toNat) ++ [0x65, 0x2D] ++ natDigits (-k).toNat)  -- …e-…

/-- A number. -/
def printNumber : DomNumber → List UInt8
  | .int v => (if v < 0 then [0x2D] else []) ++ natDigits v.natAbs
  | .uint v => natDigits v
  | .double bits => printDouble bits

mutual
/-- A value. -/
def printValue : DomValue → List UInt8
  | .null => [0x6E, 0x75, 0x6C, 0x6C]
  | .bool true => [0x74, 0x72, 0x75, 0x65]
  | .bool false => [0x66, 0x61, 0x6C, 0x73, 0x65]
  | .number n => printNumber n
  | .string s => printString s
  | .array [] => [0x5B, 0x5D]
  | .array (v :: vs) => 0x5B :: (printValue v ++ printMoreElements vs)
  | .object [] => [0x7B, 0x7D]
  | .object ((k, v) :: ms) => 0x7B :: (printString k ++ 0x3A :: (printValue v ++ printMoreMembers ms))
/-- The elements after the first, each preceded by a comma, and the closing bracket. -/
def printMoreElements : List DomValue → List UInt8
  | [] => [0x5D]
  | v :: vs => 0x2C :: (printValue v ++ printMoreElements vs)
/-- The members after the first, each preceded by a comma, and the closing brace. -/
def printMoreMembers : List (List UInt8 × DomValue) → List UInt8
  | [] => [0x7D]
  | (k, v) :: ms => 0x2C :: (printString k ++ 0x3A :: (printValue v ++ printMoreMembers ms))
end

/-- **The JSON text of a value.** -/
def printJson (v : DomValue) : ByteArray := ⟨(printValue v).toArray⟩

/-- A number as the kernel writes it: an `int` in `[-2^63, 2^63)`, a `uint` in `[2^63, 2^64)`
    (smaller non-negative integers are `int`s), a `double` that is finite. -/
def DomNumber.WellFormed : DomNumber → Prop
  | .int v => -2 ^ 63 ≤ v ∧ v < 2 ^ 63
  | .uint v => 2 ^ 63 ≤ v ∧ v < 2 ^ 64
  | .double bits => bits.toNat % 2 ^ 63 < 0x7ff * 2 ^ 52

mutual
/-- A value some JSON text denotes: well-formed numbers, and strings and object names that are
    UTF-8. -/
def DomValue.WellFormed : DomValue → Prop
  | .null => True
  | .bool _ => True
  | .number n => n.WellFormed
  | .string s => Grammar.Utf8 s
  | .array vs => DomValue.WellFormedElements vs
  | .object ms => DomValue.WellFormedMembers ms
/-- Every element is well-formed. -/
def DomValue.WellFormedElements : List DomValue → Prop
  | [] => True
  | v :: vs => v.WellFormed ∧ DomValue.WellFormedElements vs
/-- Every name is UTF-8 and every value is well-formed. -/
def DomValue.WellFormedMembers : List (List UInt8 × DomValue) → Prop
  | [] => True
  | (k, v) :: ms => Grammar.Utf8 k ∧ v.WellFormed ∧ DomValue.WellFormedMembers ms
end

end SimdJson.Format
