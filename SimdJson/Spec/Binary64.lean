import SimdJson.Format.Tape

/-!
# What "the nearest double" means

`decimalToBinary64` (`Format/Tape.lean`) computes the double nearest a decimal number by an
algorithm: a logarithm estimate, a quantum, a rounding division, a bit-packing formula. This file
says what the answer must *be*, in terms of rational numbers only, so that the algorithm need
not be read:

* `binary64Value bits` is the number a finite double denotes (IEEE 754, §3.4);
* `IsNearestEven x bits` says `bits` is the finite double nearest `x`, ties to even (§4.3.1,
  roundTiesToEven);
* `overflowThreshold` is where roundTiesToEven starts returning infinity (§4.3.1: "an infinitely
  precise result with magnitude at least `b^emax (b − ½ b^(1−p))` shall round to ∞").

`RoundingStatement` is the theorem to prove: `decimalToBinary64` returns the nearest double with
the right sign, and `none` exactly when the value rounds to infinity. `NearestUniqueStatement`
says the nearest double is unique, so this determines the function completely.
-/

namespace SimdJson.Format

/-- The exact value of the decimal `mantissa · 10^exponent`. -/
def decimal (mantissa : Nat) (exponent : Int) : Rat := (mantissa : Rat) * (10 : Rat) ^ exponent

/-- A finite double with the sign bit clear, as a bit pattern: the 11-bit exponent field is not
    all ones. -/
def IsFiniteBits (bits : Nat) : Prop := bits < 0x7ff * 2 ^ 52

/-- **The number a finite non-negative double denotes.** With exponent field `e = bits / 2^52`
    and fraction field `f = bits % 2^52`: a subnormal `f · 2^-1074` if `e = 0`, and otherwise
    `(1 + f / 2^52) · 2^(e - 1023) = (2^52 + f) · 2^(e - 1075)`. -/
def binary64Value (bits : Nat) : Rat :=
  let e : Nat := bits / 2 ^ 52
  let f : Nat := bits % 2 ^ 52
  if e = 0 then (f : Rat) * (2 : Rat) ^ (-1074 : Int)
  else (((2 ^ 52 + f : Nat) : Rat)) * (2 : Rat) ^ ((e : Int) - 1075)

/-- **`bits` is the finite double nearest `x`, ties to even**: every other finite double is
    farther from `x`, or equally far while `bits` has an even last digit. -/
def IsNearestEven (x : Rat) (bits : Nat) : Prop :=
  IsFiniteBits bits ∧
  ∀ other : Nat, IsFiniteBits other → other ≠ bits →
    (x - binary64Value bits).abs < (x - binary64Value other).abs ∨
    ((x - binary64Value bits).abs = (x - binary64Value other).abs ∧ bits % 2 = 0)

/-- From here on a positive number rounds to infinity: `2^1024 − 2^970`, half a unit in the last
    place above the largest double `2^1024 − 2^971` (the tie goes up, to the even `2^1024`). -/
def overflowThreshold : Rat := (2 : Rat) ^ (1024 : Nat) - (2 : Rat) ^ (970 : Nat)

/-- **`decimalToBinary64` is correct rounding** (to be proved). For the decimal
    `(-1)^negative · mantissa · 10^exponent`:

    * it returns `none` exactly when the magnitude is at least `overflowThreshold`, that is,
      when the value rounds to an infinity;
    * otherwise it returns a double whose sign bit is `negative` and whose remaining 63 bits are
      the finite double nearest the magnitude, ties to even (so a zero keeps its sign, and a
      value too small to represent rounds to a zero of its sign). -/
def RoundingStatement : Prop :=
  ∀ (negative : Bool) (mantissa : Nat) (exponent : Int),
    match decimalToBinary64 negative mantissa exponent with
    | none => overflowThreshold ≤ decimal mantissa exponent
    | some d =>
      decimal mantissa exponent < overflowThreshold ∧
      d.toNat / 2 ^ 63 = (if negative then 1 else 0) ∧
      IsNearestEven (decimal mantissa exponent) (d.toNat % 2 ^ 63)

/-- **The nearest double is unique** (to be proved): `IsNearestEven x` holds of at most one bit
    pattern. With `RoundingStatement`, `decimalToBinary64` is the only function that rounds
    correctly. -/
def NearestUniqueStatement : Prop :=
  ∀ (x : Rat) (a b : Nat), IsNearestEven x a → IsNearestEven x b → a = b

end SimdJson.Format
