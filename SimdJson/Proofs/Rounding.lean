import SimdJson.Proofs.Rounding.Nearest

/-!
# `decimalToBinary64` rounds correctly (`RoundingStatement`), and the nearest double is
unique (`NearestUniqueStatement`)

The work is in `Rounding/Value.lean` (the value of a bit pattern, monotonicity, nearness from
the two neighbours, uniqueness), `Rounding/Bits.lean` (what `binary64Bits a b` computes, as
rational inequalities) and `Rounding/Nearest.lean` (nearest, and the overflow threshold). Here:
the decimal `m · 10^e` is the fraction `a / b` that `decimalToBinary64` hands to
`binary64Bits`, zero is handled, and the sign bit is put back.
-/

namespace SimdJson.Proofs.Rounding

open SimdJson.Format

theorem decimal_eq (m : Nat) (e : Int) :
    decimal m e = ((m * 10 ^ e.toNat : Nat) : Rat) / ((10 ^ (-e).toNat : Nat) : Rat) := by
  unfold decimal
  by_cases he : 0 ≤ e
  · rw [show (-e).toNat = 0 by omega, show e = ((e.toNat : Nat) : Int) by omega,
      Rat.zpow_natCast, Int.toNat_natCast]
    push_cast
    rw [Rat.div_def]
    grind
  · rw [show e.toNat = 0 by omega, show e = -(((-e).toNat : Nat) : Int) by omega,
      Rat.zpow_neg, Rat.zpow_natCast, show (-(-(((-e).toNat : Nat) : Int))).toNat = (-e).toNat by omega]
    push_cast
    rw [Rat.div_def]
    grind

theorem nearest_zero : IsNearestEven 0 0 := by
  apply nearest_of_neighbors
  · unfold IsFiniteBits; omega
  · intro _
    left
    have := value_strictMono (show 0 < 1 by omega)
    simp only [dist, value_zero] at *
    simp only [Rat.abs]
    grind
  · intro h; omega

end SimdJson.Proofs.Rounding

namespace SimdJson.Format

open SimdJson.Proofs.Rounding

theorem nearest_unique : NearestUniqueStatement := nearest_unique'

theorem decimal_rounding : RoundingStatement := by
  intro neg m e
  have hsign : (if neg = true then 2 ^ 63 else 0 : Nat) = 0 ∨
      (if neg = true then 2 ^ 63 else 0 : Nat) = 2 ^ 63 := by
    cases neg <;> simp
  cases hd : decimalToBinary64 neg m e with
  | none =>
    simp only []
    unfold decimalToBinary64 at hd
    dsimp only at hd
    by_cases hm : m = 0
    · subst hm; simp at hd
    · rw [if_neg (by simpa using hm), binary64Bits_def] at hd
      have ha : 0 < m * 10 ^ e.toNat := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hb : 0 < 10 ^ (-e).toNat := Nat.pow_pos (by omega)
      by_cases hfin : bitsOf (m * 10 ^ e.toNat) (10 ^ (-e).toNat) < 0x7ff * 2 ^ 52
      · rw [if_pos hfin] at hd; simp at hd
      · rw [decimal_eq]
        exact bits_overflow ha hb hfin
  | some d =>
    simp only []
    unfold decimalToBinary64 at hd
    dsimp only at hd
    by_cases hm : m = 0
    · subst hm
      simp only [show ((0 : Nat) == 0) = true from rfl, if_true, Option.some.injEq] at hd
      subst hd
      have hdec : decimal 0 e = 0 := by unfold decimal; simp
      rw [hdec, UInt64.toNat_ofNat']
      refine ⟨threshold_pos, ?_, ?_⟩
      · cases neg <;> simp
      · have : (if neg = true then 2 ^ 63 else 0 : Nat) % 2 ^ 64 % 2 ^ 63 = 0 := by
          cases neg <;> simp
        rw [this]; exact nearest_zero
    · rw [if_neg (by simpa using hm), binary64Bits_def] at hd
      have ha : 0 < m * 10 ^ e.toNat := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hb : 0 < 10 ^ (-e).toNat := Nat.pow_pos (by omega)
      by_cases hfin : bitsOf (m * 10 ^ e.toNat) (10 ^ (-e).toNat) < 0x7ff * 2 ^ 52
      · rw [if_pos hfin] at hd
        simp only [Option.map_some, Option.some.injEq] at hd
        subst hd
        rw [decimal_eq, UInt64.toNat_ofNat']
        have hN := bits_nearest ha hb hfin
        have hB := bits_below ha hb hfin
        generalize bitsOf (m * 10 ^ e.toNat) (10 ^ (-e).toNat) = n at *
        refine ⟨hB, ?_, ?_⟩
        · cases neg <;> simp at hsign ⊢ <;> omega
        · have : ((if neg = true then 2 ^ 63 else 0 : Nat) + n) % 2 ^ 64 % 2 ^ 63 = n := by
            rcases hsign with h | h <;> rw [h] <;> omega
          rw [this]
          exact hN
      · rw [if_neg hfin] at hd; simp at hd

end SimdJson.Format
