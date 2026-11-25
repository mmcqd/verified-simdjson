import SimdJson.Proofs.NumMant.Mask

/-!
# Number mantissa: `rbit`, `clz` on the nibble mask give `4 * digitRun`
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib SimdJson.Spec
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes nibbleMask)

theorem countLeadingZeros_msb {n : Nat} (bv : BitVec n) (p : Nat) (hp : p < n)
    (hset : bv.getLsbD p = true) (hhi : ∀ j, p < j → j < n → bv.getLsbD j = false) :
    countLeadingZeros bv = n - 1 - p := by
  unfold countLeadingZeros
  suffices ∀ k, p < k → k ≤ n → countLeadingZeros.loop bv k = n - 1 - p from
    this n hp (Nat.le_refl n)
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hpk hkn
    unfold countLeadingZeros.loop
    by_cases hEq : k = p
    · subst hEq; simp [hset]
    · have hgt : p < k := by omega
      have hfl : bv.getLsbD k = false := hhi k hgt (by omega)
      simp only [hfl, Bool.false_eq_true, ↓reduceIte]
      exact ih hgt (by omega)

/-- `rbit` then `clz` counts the trailing zeros. -/
theorem clz_rbit (x : BitVec 64) (m : Nat) (hm : m < 64)
    (hz : x &&& BitVec.ofNat 64 (2 ^ m - 1) = 0#64) (hb : x.getLsbD m = true) :
    countLeadingZeros (reverseBits x) = m := by
  have hlow : ∀ i, i < m → x.getLsbD i = false := by
    intro i hi
    have h1 := congrArg (fun z => z.getLsbD i) hz
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
      BitVec.getLsbD_zero] at h1
    have : i < 64 := by omega
    simpa [this, hi] using h1
  rw [reverseBits_eq_reverse, countLeadingZeros_msb _ (63 - m) (by omega)]
  · omega
  · rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
    simp only [show 63 - m < 64 by omega, decide_true, Bool.true_and]
    rw [show 64 - 1 - (63 - m) = m by omega]; exact hb
  · intro j hj hj64
    rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
    simp only [hj64, decide_true, Bool.true_and]
    exact hlow _ (by omega)

/-- The nibble mask as an expression in the 16 digit tests. -/
def nibE (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Bool) : BitVec 64 :=
  (if c0 = true then 0#64 else 15#64) + 16#64 * ((if c1 = true then 0#64 else 15#64) + 16#64 *
  ((if c2 = true then 0#64 else 15#64) + 16#64 * ((if c3 = true then 0#64 else 15#64) + 16#64 *
  ((if c4 = true then 0#64 else 15#64) + 16#64 * ((if c5 = true then 0#64 else 15#64) + 16#64 *
  ((if c6 = true then 0#64 else 15#64) + 16#64 * ((if c7 = true then 0#64 else 15#64) + 16#64 *
  ((if c8 = true then 0#64 else 15#64) + 16#64 * ((if c9 = true then 0#64 else 15#64) + 16#64 *
  ((if c10 = true then 0#64 else 15#64) + 16#64 * ((if c11 = true then 0#64 else 15#64) + 16#64 *
  ((if c12 = true then 0#64 else 15#64) + 16#64 * ((if c13 = true then 0#64 else 15#64) + 16#64 *
  ((if c14 = true then 0#64 else 15#64) + 16#64 * ((if c15 = true then 0#64 else
  15#64))))))))))))))))

theorem mask_nibE (rd : Nat → UInt8) (d : Nat) :
    BitVec.ofNat 64 (nibbleMask rd d) = nibE (isDigit (rd d)) (isDigit (rd (d + 1)))
      (isDigit (rd (d + 2))) (isDigit (rd (d + 3))) (isDigit (rd (d + 4)))
      (isDigit (rd (d + 5))) (isDigit (rd (d + 6))) (isDigit (rd (d + 7)))
      (isDigit (rd (d + 8))) (isDigit (rd (d + 9))) (isDigit (rd (d + 10)))
      (isDigit (rd (d + 11))) (isDigit (rd (d + 12))) (isDigit (rd (d + 13)))
      (isDigit (rd (d + 14))) (isDigit (rd (d + 15))) := by
  simp only [nibbleMask, List.range, List.range.loop, List.foldr, Nat.add_zero, Nat.mul_zero,
    BitVec.ofNat_add, BitVec.ofNat_mul, apply_ite (BitVec.ofNat 64), nibE]

/-- All 16 bytes are digits iff the mask is zero. -/
theorem nibE_zero (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Bool) :
    nibE c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 = 0#64 ↔ (c0 = true ∧ c1 = true ∧ c2 = true ∧ c3 = true ∧ c4 = true ∧ c5 = true ∧ c6 = true ∧ c7 = true ∧ c8 = true ∧ c9 = true ∧ c10 = true ∧ c11 = true ∧ c12 = true ∧ c13 = true ∧ c14 = true ∧ c15 = true) := by
  unfold nibE
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide
  · intro h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
    bv_decide

theorem mask_zero_iff (rd : Nat → UInt8) (d : Nat) :
    BitVec.ofNat 64 (nibbleMask rd d) = 0#64 ↔ digitRun rd d 16 = 16 := by
  rw [mask_nibE, nibE_zero]
  constructor
  · intro h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
    apply digitRun_eq_of rd d 16 16 (Nat.le_refl _) _ (by omega)
    intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
      j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> assumption
  · intro h
    have hd := digitRun_digit rd d 16
    rw [h] at hd
    refine ⟨hd 0 (by decide), hd 1 (by decide), hd 2 (by decide), hd 3 (by decide), hd 4 (by decide), hd 5 (by decide), hd 6 (by decide), hd 7 (by decide), hd 8 (by decide), hd 9 (by decide), hd 10 (by decide), hd 11 (by decide), hd 12 (by decide), hd 13 (by decide), hd 14 (by decide), hd 15 (by decide)⟩

theorem mask_ctz (rd : Nat → UInt8) (d : Nat) (hk : digitRun rd d 16 < 16) :
    countLeadingZeros (reverseBits (BitVec.ofNat 64 (nibbleMask rd d))) =
      4 * digitRun rd d 16 := by
  have hd := digitRun_digit rd d 16
  have hs := digitRun_stop rd d 16 hk
  generalize digitRun rd d 16 = K at hd hs hk ⊢
  rw [mask_nibE]
  have hcases : K = 0 ∨ K = 1 ∨ K = 2 ∨ K = 3 ∨ K = 4 ∨ K = 5 ∨ K = 6 ∨ K = 7 ∨ K = 8 ∨
    K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12 ∨ K = 13 ∨ K = 14 ∨ K = 15 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · apply clz_rbit _ _ (by decide)
    all_goals (simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); have h6 := hd 6 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); have h6 := hd 6 (by decide); have h7 := hd 7 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); have h6 := hd 6 (by decide); have h7 := hd 7 (by decide); have h8 := hd 8 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); have h6 := hd 6 (by decide); have h7 := hd 7 (by decide); have h8 := hd 8 (by decide); have h9 := hd 9 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); have h6 := hd 6 (by decide); have h7 := hd 7 (by decide); have h8 := hd 8 (by decide); have h9 := hd 9 (by decide); have h10 := hd 10 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); have h6 := hd 6 (by decide); have h7 := hd 7 (by decide); have h8 := hd 8 (by decide); have h9 := hd 9 (by decide); have h10 := hd 10 (by decide); have h11 := hd 11 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); have h6 := hd 6 (by decide); have h7 := hd 7 (by decide); have h8 := hd 8 (by decide); have h9 := hd 9 (by decide); have h10 := hd 10 (by decide); have h11 := hd 11 (by decide); have h12 := hd 12 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); have h6 := hd 6 (by decide); have h7 := hd 7 (by decide); have h8 := hd 8 (by decide); have h9 := hd 9 (by decide); have h10 := hd 10 (by decide); have h11 := hd 11 (by decide); have h12 := hd 12 (by decide); have h13 := hd 13 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)
  · apply clz_rbit _ _ (by decide)
    all_goals (have h0 := hd 0 (by decide); have h1 := hd 1 (by decide); have h2 := hd 2 (by decide); have h3 := hd 3 (by decide); have h4 := hd 4 (by decide); have h5 := hd 5 (by decide); have h6 := hd 6 (by decide); have h7 := hd 7 (by decide); have h8 := hd 8 (by decide); have h9 := hd 9 (by decide); have h10 := hd 10 (by decide); have h11 := hd 11 (by decide); have h12 := hd 12 (by decide); have h13 := hd 13 (by decide); have h14 := hd 14 (by decide); simp only [Nat.add_zero] at *; unfold nibE; bv_decide)

end SimdJson.Stage2.NumMant
