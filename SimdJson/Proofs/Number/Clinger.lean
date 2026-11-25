import SimdJson.Proofs.Number.Dtb

/-!
# The Clinger quotient is finite

`clingerBits sig f` is `(nearestBits sig (-f)).getD 0`; for `sig < 2^47` the value
`sig / 10^f < 2^47` is far below the overflow threshold, so `nearestBits` is `some`.
-/

namespace SimdJson.Proofs.Number

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

theorem roundHalfEven_le (x y : Nat) : roundHalfEven x y ≤ x / y + 1 := by
  unfold roundHalfEven
  simp only
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem binary64Bits_isSome (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hab : a < b * 2 ^ 47) :
    ∃ r, binary64Bits a b = some r := by
  obtain ⟨h1, h2⟩ := floorLog2_spec a b ha hb
  unfold binary64Bits
  simp only
  generalize floorLog2 a b = L at h1 h2 ⊢
  have hL : L ≤ 46 := by
    by_cases hL : L ≤ 46
    · exact hL
    · exfalso
      have := atLeastTwoPow_anti a b (show ((47 : Nat) : Int) - ((0 : Nat) : Int) ≤ L by omega) h1
      rw [atLeastTwoPow_sub] at this
      simp at this; omega
  -- the scaled numerator stays below `b · 2^53`
  have hK : a * 2 ^ (-(max (L - 52) (-1074))).toNat < b * 2 ^ 53 := by
    by_cases hL1 : 0 ≤ L + 1
    · obtain ⟨Y, hY⟩ : ∃ Y : Nat, L + 1 = Y := ⟨(L + 1).toNat, by omega⟩
      have h2' := h2
      rw [show L + 1 = ((Y : Nat) : Int) - ((0 : Nat) : Int) by omega, atLeastTwoPow_sub] at h2'
      simp at h2'
      have hk : (-(max (L - 52) (-1074))).toNat = 53 - Y := by omega
      rw [hk]
      have : b * 2 ^ 53 = b * 2 ^ Y * 2 ^ (53 - Y) := by
        rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega
      rw [this]
      exact Nat.mul_lt_mul_of_pos_right h2' (Nat.two_pow_pos _)
    · obtain ⟨X, hX⟩ : ∃ X : Nat, L + 1 = -(X : Int) := ⟨(-(L + 1)).toNat, by omega⟩
      have h2' := h2
      rw [show L + 1 = ((0 : Nat) : Int) - ((X : Nat) : Int) by omega, atLeastTwoPow_sub] at h2'
      simp at h2'
      have hk : (-(max (L - 52) (-1074))).toNat ≤ 53 + X := by omega
      calc a * 2 ^ (-(max (L - 52) (-1074))).toNat ≤ a * 2 ^ (53 + X) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
        _ = a * 2 ^ X * 2 ^ 53 := by rw [Nat.pow_add, Nat.mul_comm (2 ^ 53), Nat.mul_assoc]
        _ < b * 2 ^ 53 := Nat.mul_lt_mul_of_pos_right h2' (Nat.two_pow_pos _)
  have hk0 : (max (L - 52) (-1074)).toNat = 0 := by omega
  have hk1 : (max (L - 52) (-1074) + 1074).toNat ≤ 1068 := by omega
  rw [hk0, Nat.pow_zero, Nat.mul_one]
  have hs := roundHalfEven_le (a * 2 ^ (-(max (L - 52) (-1074))).toNat) b
  have hdiv : a * 2 ^ (-(max (L - 52) (-1074))).toNat / b < 2 ^ 53 :=
    (Nat.div_lt_iff_lt_mul hb).mpr (by rw [Nat.mul_comm (2 ^ 53)]; exact hK)
  refine ⟨_, if_pos ?_⟩
  have : (max (L - 52) (-1074) + 1074).toNat * 2 ^ 52 ≤ 1068 * 2 ^ 52 := Nat.mul_le_mul_right _ hk1
  omega

theorem nearestBits_isSome (sig f : Nat) (h : sig < 2 ^ 47) :
    ∃ b, nearestBits sig (-(f : Int)) = some b := by
  unfold nearestBits decimalToBinary64
  by_cases h0 : sig = 0
  · subst h0; simp
  · have h0' : (sig == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, ite_false]
    have e1 : (-(f : Int)).toNat = 0 := by omega
    have e2 : (-(-(f : Int))).toNat = f := by omega
    rw [e1, e2, Nat.pow_zero, Nat.mul_one]
    obtain ⟨r, hr⟩ := binary64Bits_isSome sig (10 ^ f) (by omega) (Nat.pow_pos (by decide)) (by
      have : 1 ≤ 10 ^ f := Nat.pow_pos (by decide)
      have := Nat.mul_le_mul_right (2 ^ 47) this
      omega)
    rw [hr]; simp

end SimdJson.Proofs.Number
