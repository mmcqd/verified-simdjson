import SimdJson.Proofs.Clinger.Basic

/-!
# Division of two exactly represented doubles is correctly rounded

`div_core`: the rounding `fpDiv` performs on the long quotient of the two significands is the
specification's `binary64Bits a b`, for any integers `0 < a, b < 2^53`.
-/

namespace SimdJson.Proofs.Clinger

open Arm64 SimdJson.Format SimdJson.Proofs.Float

theorem div_core {a b mA mB La Lb t : Nat} (ha : 0 < a) (hb : 0 < b)
    (hLa : La ≤ 52) (hLb : Lb ≤ 52)
    (hmA : mA = a * 2 ^ (52 - La)) (hmB : mB = b * 2 ^ (52 - Lb))
    (hB1 : 2 ^ 52 ≤ mB)
    (ht1 : 54 ≤ t) (ht2 : t ≤ 55)
    (hq1 : 2 ^ (53 + t) ≤ mA * 2 ^ 108 / mB) (hq2 : mA * 2 ^ 108 / mB < 2 ^ (54 + t)) :
    binary64Bits a b = some (roundDyadic fpFormat64 .RNE false (mA * 2 ^ 108 / mB)
      ((La : Int) - Lb - 108) (mA * 2 ^ 108 % mB != 0)).1 := by
  have hmB0 : 0 < mB := by have := Nat.two_pow_pos 52; omega
  have hD0 : 0 < mB * 2 ^ t := Nat.mul_pos hmB0 (Nat.two_pow_pos t)
  -- the 54-bit truncation
  have hMdef : mA * 2 ^ 108 / mB / 2 ^ t = mA * 2 ^ 108 / (mB * 2 ^ t) := Nat.div_div_eq_div_mul _ _ _
  have hM1 : 2 ^ 53 ≤ mA * 2 ^ 108 / mB / 2 ^ t := by
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).2; rw [← Nat.pow_add]; exact hq1
  have hM2 : mA * 2 ^ 108 / mB / 2 ^ t < 2 ^ 54 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).2; rw [← Nat.pow_add]; exact hq2
  -- the exact value at scale `2^(k-1)`
  have hsB : sB b ((La : Int) - Lb - 108 + t + 1 - 1) = b := by
    unfold sB; rw [show ((La : Int) - Lb - 108 + t + 1 - 1).toNat = 0 by omega]; simp
  have hsA : sA a ((La : Int) - Lb - 108 + t + 1 - 1) = a * 2 ^ (Lb + 108 - t - La) := by
    unfold sA; rw [show (-((La : Int) - Lb - 108 + t + 1 - 1)).toNat = Lb + 108 - t - La by omega]
  have hrel : a * 2 ^ (Lb + 108 - t - La) * (mB * 2 ^ t) = b * (mA * 2 ^ 108) := by
    subst hmA hmB
    calc a * 2 ^ (Lb + 108 - t - La) * (b * 2 ^ (52 - Lb) * 2 ^ t)
        = a * b * (2 ^ (Lb + 108 - t - La) * 2 ^ (52 - Lb) * 2 ^ t) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = a * b * 2 ^ (160 - La) := by
          rw [← Nat.pow_add, ← Nat.pow_add, show Lb + 108 - t - La + (52 - Lb) + t = 160 - La by omega]
      _ = a * b * (2 ^ (52 - La) * 2 ^ 108) := by
          rw [← Nat.pow_add, show 52 - La + 108 = 160 - La by omega]
      _ = b * (a * 2 ^ (52 - La) * 2 ^ 108) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [← hsA] at hrel
  rw [← hsB] at hrel
  generalize hAdef : sA a ((La : Int) - Lb - 108 + t + 1 - 1) = A at hrel ⊢
  generalize hBdef : sB b ((La : Int) - Lb - 108 + t + 1 - 1) = B at hrel ⊢
  have hB0 : 0 < B := by rw [← hBdef, hsB]; exact hb
  generalize hN : mA * 2 ^ 108 = N at *
  generalize hDdef : mB * 2 ^ t = D at *
  generalize hMd : N / mB / 2 ^ t = M at *
  have hMD1 : M * D ≤ N := by rw [hMdef]; exact Nat.div_mul_le_self N D
  have hMD2 : N < (M + 1) * D := by
    rw [hMdef, Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add hD0
  have hle : M * B ≤ A := by
    apply Nat.le_of_mul_le_mul_right (c := D) _ hD0
    rw [hrel, Nat.mul_comm M B, Nat.mul_assoc]
    exact Nat.mul_le_mul_left B hMD1
  have hlt : A < (M + 1) * B := by
    apply Nat.lt_of_mul_lt_mul_right (a := D)
    rw [hrel, Nat.mul_comm (M + 1) B, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hMD2 hB0
  have htie : A = M * B ↔ N = M * D := by
    constructor
    · intro h
      apply Nat.eq_of_mul_eq_mul_left hB0
      rw [← hrel, h, Nat.mul_comm M B, Nat.mul_assoc]
    · intro h
      apply Nat.eq_of_mul_eq_mul_right hD0
      rw [hrel, h, Nat.mul_comm M B, Nat.mul_assoc]
  have hmod : N = M * D ↔ (N % mB = 0 ∧ N / mB % 2 ^ t = 0) := by
    have h1 : N % D = N % mB + mB * (N / mB % 2 ^ t) := by rw [← hDdef]; exact Nat.mod_mul
    have h2 : N = M * D ↔ N % D = 0 := by
      have := Nat.div_add_mod N D
      rw [hMdef]; constructor
      · intro h; rw [Nat.mul_comm] at h; omega
      · intro h; rw [Nat.mul_comm]; omega
    rw [h2, h1]
    constructor
    · intro h
      refine ⟨by omega, ?_⟩
      rcases Nat.eq_zero_or_pos (N / mB % 2 ^ t) with h3 | h3
      · exact h3
      · have := Nat.mul_pos hmB0 h3; omega
    · intro ⟨h3, h4⟩; rw [h3, h4, Nat.mul_zero]
  have hk1 : -1074 ≤ (La : Int) - Lb - 108 + t + 1 := by omega
  rw [binary64Bits_of_trunc ha hb ((La : Int) - Lb - 108 + t + 1) M hk1 hM1 hM2]
  · rw [← hMd]
    apply rd_trunc _ _ _ _ _ hq1 hq2 hk1 (by omega)
    rw [hMd]
    rw [hAdef, hBdef, decide_eq_true_eq, htie, hmod, bne_eq_false_iff_eq]
    constructor
    · intro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩
    · intro ⟨h1, h2, h3⟩; exact ⟨h1, h3, h2⟩
  · rw [hAdef, hBdef, Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
    have := Nat.mul_pos (show 0 < M by omega) hB0
    omega
  · rw [hAdef, hBdef]; exact hlt
  · rw [hAdef, hBdef]; exact fun _ => hle

theorem fpDiv_fin (x y : BitVec 64) {mA mB : Nat} {eA eB : Int}
    (hx : fpFormat64.unpackFp x = .finite false mA eA)
    (hy : fpFormat64.unpackFp y = .finite false mB eB)
    (hmx : x.msb = false) (hmy : y.msb = false) :
    (fpDiv64 x y).toNat =
      (roundDyadic fpFormat64 .RNE false (mA * 2 ^ 108 / mB) (eA - eB - 108)
        (mA * 2 ^ 108 % mB != 0)).1 % 2 ^ 64 := by
  have hsh : 2 * fpFormat64.fracBits + 4 = 108 := rfl
  have hw : fpFormat64.width = 64 := rfl
  have hI : Int.ofNat 108 = 108 := rfl
  have hmx' : @BitVec.msb fpFormat64.width x = false := hmx
  have hmy' : @BitVec.msb fpFormat64.width y = false := hmy
  have hto : ∀ R, @BitVec.toNat fpFormat64.width (BitVec.ofNat fpFormat64.width R) = R % 2 ^ 64 :=
    fun R => by rw [BitVec.toNat_ofNat, hw]
  unfold fpDiv64 fpDiv processNaNs2
  simp only [hx, hy, hmx', hmy', bne_self_eq_false, hsh, hI, Nat.shiftLeft_eq]
  exact hto _

theorem sig_bounds {n : Nat} (h0 : 0 < n) (h1 : n < 2 ^ 53) :
    n.log2 ≤ 52 ∧ 2 ^ 52 ≤ n * 2 ^ (52 - n.log2) ∧ n * 2 ^ (52 - n.log2) < 2 ^ 53 := by
  have ⟨hL1, hL2⟩ := log2_bounds h0
  have hL : n.log2 ≤ 52 := by
    have := Nat.lt_of_le_of_lt hL1 h1
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).1 this)
  refine ⟨hL, ?_, ?_⟩
  · have := Nat.mul_le_mul_right (2 ^ (52 - n.log2)) hL1
    rwa [← Nat.pow_add, show n.log2 + (52 - n.log2) = 52 by omega] at this
  · have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (52 - n.log2))
    rwa [← Nat.pow_add, show n.log2 + 1 + (52 - n.log2) = 53 by omega] at this

theorem div_exact {a b : Nat} (ha0 : 0 < a) (ha : a < 2 ^ 53) (hb0 : 0 < b) (hb : b < 2 ^ 53) :
    some (fpDiv64 (BitVec.ofNat 64 (exactBits a)) (BitVec.ofNat 64 (exactBits b))).toNat =
      binary64Bits a b := by
  obtain ⟨hLa, hA1, hA2⟩ := sig_bounds ha0 ha
  obtain ⟨hLb, hB1, hB2⟩ := sig_bounds hb0 hb
  have hE : (a.log2 : Int) - 52 - ((b.log2 : Int) - 52) - 108 =
      (a.log2 : Int) - b.log2 - 108 := by omega
  rw [fpDiv_fin _ _ (unpack_exact ha0 ha) (unpack_exact hb0 hb) (msb64 (exactBits_lt ha0 ha))
    (msb64 (exactBits_lt hb0 hb)), hE]
  -- the long quotient has 108 or 109 bits
  have hmB0 : 0 < b * 2 ^ (52 - b.log2) := by omega
  have hq1 : 2 ^ 107 ≤ a * 2 ^ (52 - a.log2) * 2 ^ 108 / (b * 2 ^ (52 - b.log2)) := by
    apply (Nat.le_div_iff_mul_le hmB0).2
    calc 2 ^ 107 * (b * 2 ^ (52 - b.log2)) ≤ 2 ^ 107 * 2 ^ 53 := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ 52 * 2 ^ 108 := by simp only [← Nat.pow_add]
      _ ≤ _ := Nat.mul_le_mul_right _ hA1
  have hq2 : a * 2 ^ (52 - a.log2) * 2 ^ 108 / (b * 2 ^ (52 - b.log2)) < 2 ^ 109 := by
    apply (Nat.div_lt_iff_lt_mul hmB0).2
    calc a * 2 ^ (52 - a.log2) * 2 ^ 108 < 2 ^ 53 * 2 ^ 108 :=
          Nat.mul_lt_mul_of_pos_right hA2 (Nat.two_pow_pos _)
      _ = 2 ^ 109 * 2 ^ 52 := by simp only [← Nat.pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _ hB1
  have hcore : binary64Bits a b = some (roundDyadic fpFormat64 .RNE false
      (a * 2 ^ (52 - a.log2) * 2 ^ 108 / (b * 2 ^ (52 - b.log2)))
      ((a.log2 : Int) - b.log2 - 108)
      (a * 2 ^ (52 - a.log2) * 2 ^ 108 % (b * 2 ^ (52 - b.log2)) != 0)).1 := by
    by_cases hc : 2 ^ 108 ≤ a * 2 ^ (52 - a.log2) * 2 ^ 108 / (b * 2 ^ (52 - b.log2))
    · exact div_core (t := 55) ha0 hb0 hLa hLb rfl rfl hB1 (by omega) (by omega) hc hq2
    · exact div_core (t := 54) ha0 hb0 hLa hLb rfl rfl hB1 (by omega) (by omega) hq1 (by omega)
  have hlt := binary64Bits_lt hcore
  rw [hcore, Nat.mod_eq_of_lt (by omega)]

end SimdJson.Proofs.Clinger
