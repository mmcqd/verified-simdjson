import SimdJson.Format.Tape
import SimdJson.Format.Stage2Tables

/-!
# The kernel's decimal-to-double arithmetic, as pure functions

`asm/stage2.S` turns a decimal significand `sig` (a `uint64_t`, non-zero) and a decimal exponent
`q` into a binary64 by a variant of the Eisel–Lemire algorithm: one 64×64→128-bit multiplication
by a tabulated power of five, with explicit detection of the cases where 128 bits cannot decide
the rounding. This file transcribes that integer arithmetic, instruction block by instruction
block, into functions on `Nat` / `Int`, so that

* the machine-code proof only has to show the registers compute these functions (bit-vector
  reasoning, no number theory), and
* the number theory — that the functions return the correctly rounded double whenever they
  return one — is a pure statement (`ElInlineCorrectStatement`, `ElGeneralCorrectStatement`).

Like the model in `Model/Stage2.lean`, this is an intermediate description and not part of any
specification; it is tested against `decimalToBinary64` (`scripts/spec/FloatCheck.lean`).

All results are bit patterns *without* the sign bit; the kernel ORs the sign in afterwards.
-/

namespace SimdJson.Model.Stage2

open SimdJson.Format SimdJson.Format.Stage2Tables

/-- Number of leading zero bits of a non-zero 64-bit value (`clz`). -/
def clz64 (x : Nat) : Nat := 63 - Nat.log2 x

/-- **The inline fast path** (`EISEL_LEMIRE_Q48` in `asm/stage2.S`), for `0 < sig < 2^64`:
    `some bits` if it produces the double itself, `none` if it defers to the general routine
    (`q` outside `[-48, 47]`, or the 64-bit product cannot decide the rounding).

    With `i = sig << lz` (top bit set) and `T` the top 64 bits of the normalized `5^q`, it takes
    `hi:lo = i * T`, normalizes `hi` to 63 bits (`upper`), rounds its top 53 bits to nearest, and
    computes the biased exponent from `⌊217706 q / 2^16⌋ + 1086 - lz + upper` plus the
    mantissa's carry-out. It never sees a subnormal or an overflow in this range of `q`. -/
def elInline (sig : Nat) (q : Int) : Option Nat :=
  if q < -48 ∨ 47 < q then none
  else
    let t := (fastPow5 q).1
    let be := (fastPow5 q).2
    let lz := clz64 sig
    let prod := sig * 2 ^ lz * t
    let lo := prod % 2 ^ 64
    let hi := prod / 2 ^ 64
    if hi % 512 = 511 then none                          -- low 9 bits all ones: `lo`'s error matters
    else
      let upper : Nat := hi / 2 ^ 63
      let hin : Nat := hi / 2 ^ upper
      if lo ≤ 1 ∧ hin % 1024 = 512 then none             -- possible exact midpoint
      else
        let m : Nat := (hin + 512) / 1024                -- 53-bit mantissa, or 2^53 on carry
        let e : Nat := be - lz + upper + m / 2 ^ 53
        some (m % 2 ^ 52 + e % 2048 * 2 ^ 52)

/-- Outcome of the general routine. -/
inductive ElResult where
  /-- The double with these bits (sign aside). -/
  | value (bits : Nat)
  /-- The value rounds to zero. -/
  | zero
  /-- The value rounds to infinity (the kernel rejects the document). -/
  | infinite
  /-- Undecided: the kernel falls back to exact big-integer arithmetic on the number's text. -/
  | fallback
  deriving DecidableEq, Repr

/-- **The general routine** (`.Leisel_lemire_fast`), for `0 < sig < 2^64` and any `q`. Uses the
    full 128-bit table entry: a second multiplication refines the product when the first is
    inconclusive; subnormal results and near-midpoint cases it cannot settle go to the exact
    fallback. -/
def elGeneral (sig : Nat) (q : Int) : ElResult :=
  if q < -342 then .zero
  else if 308 < q then .infinite
  else
    let lz := clz64 sig
    let i := sig * 2 ^ lz
    let e0 : Int := Int.fdiv (q * 217706) 65536 + 1087 - lz
    let thi := powerOfFive128 q / 2 ^ 64
    let tlo := powerOfFive128 q % 2 ^ 64
    let lo1 := i * thi % 2 ^ 64
    let hi1 := i * thi / 2 ^ 64
    -- second product, only when the low 9 bits of `hi` are all ones
    let second := i * tlo / 2 ^ 64
    let refine := hi1 % 512 = 511
    let lo := if refine then (lo1 + second) % 2 ^ 64 else lo1
    let hi := if refine then hi1 + (lo1 + second) / 2 ^ 64 else hi1
    if refine ∧ hi % 512 = 511 ∧ 2 ^ 64 - 2 ≤ lo then .fallback
    else
      let upper : Nat := hi / 2 ^ 63
      let m54 : Nat := hi / 2 ^ (upper + 9)              -- 54 bits, top bit set
      let e : Int := e0 - (1 - (upper : Int))
      if e ≤ 0 then (if e < -54 then .zero else .fallback)
      else
        let lowZero := m54 * 2 ^ (upper + 9) = hi        -- the bits of `hi` below `m54` are zero
        if lo ≤ 1 ∧ m54 % 2 = 1 ∧ lowZero ∧ q < 0 then .fallback
        else
          -- exact midpoint (only possible for 0 ≤ q ≤ 23 with lo = 0): round to even
          let tie := lo ≤ 1 ∧ m54 % 2 = 1 ∧ lowZero ∧ q ≤ 23 ∧ lo = 0
          let m54 := if tie ∧ m54 % 4 = 1 then m54 - 1 else m54
          let m := (m54 + m54 % 2) / 2                   -- 53 bits, or 2^53 on carry
          let e := if m = 2 ^ 53 then e + 1 else e
          let m := if m = 2 ^ 53 then 2 ^ 52 else m
          if 2046 < e then .infinite
          else .value (m % 2 ^ 52 + e.toNat * 2 ^ 52)

/-! ## What is to be proved (pure) -/

/-- The bits (sign aside) of the double nearest `sig · 10^q`, or `none` if it is infinite. -/
def nearestBits (sig : Nat) (q : Int) : Option Nat :=
  (decimalToBinary64 false sig q).map (·.toNat)

/-- **The inline fast path is exact**: whenever it produces a double, it is the correctly
    rounded one. -/
def ElInlineCorrectStatement : Prop :=
  ∀ (sig : Nat) (q : Int) (bits : Nat), 0 < sig → sig < 2 ^ 64 →
    elInline sig q = some bits → nearestBits sig q = some bits

/-- **The general routine is exact** whenever it does not fall back. -/
def ElGeneralCorrectStatement : Prop :=
  ∀ (sig : Nat) (q : Int), 0 < sig → sig < 2 ^ 64 →
    match elGeneral sig q with
    | .value bits => nearestBits sig q = some bits
    | .zero => nearestBits sig q = some 0
    | .infinite => nearestBits sig q = none
    | .fallback => True

end SimdJson.Model.Stage2
