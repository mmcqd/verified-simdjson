import SimdJson.Format.Tape

/-!
# Correct rounding to binary64 from bounds on the exact value

Generic facts about the specification's `binary64Bits a b` (the double nearest `a / b`): it is
determined by a 54-bit truncation `M` of `a / b` together with bounds on the discarded part
(`binary64Bits_of_trunc`), and the two extreme cases (values below half the smallest subnormal,
values at least `2^1024`).

Rationals are never formed: `a / b / 2^j` is the pair `(sA a j, sB b j)` of naturals, and every
comparison is a cross-multiplied inequality of naturals.
-/

namespace SimdJson.Proofs.Float

open SimdJson.Format

/-- Numerator of `(a / b) / 2^j`. -/
def sA (a : Nat) (j : Int) : Nat := a * 2 ^ (-j).toNat
/-- Denominator of `(a / b) / 2^j`. -/
def sB (b : Nat) (j : Int) : Nat := b * 2 ^ j.toNat

theorem sB_pos {b : Nat} (hb : 0 < b) (j : Int) : 0 < sB b j :=
  Nat.mul_pos hb (Nat.two_pow_pos _)

/-- Halving: `(a/b)/2^j = 2 · (a/b)/2^(j+1)`. -/
theorem sA_sB_succ (a b : Nat) (j : Int) :
    sA a j * sB b (j + 1) = 2 * (sA a (j + 1) * sB b j) := by
  unfold sA sB
  rcases Int.lt_or_le j 0 with h | h
  · rw [show (-j).toNat = (-(j + 1)).toNat + 1 by omega, show (j + 1).toNat = 0 by omega,
      show j.toNat = 0 by omega, Nat.pow_succ]
    simp only [Nat.pow_zero, Nat.mul_one]
    rw [Nat.mul_comm 2, ← Nat.mul_assoc, Nat.mul_right_comm]
  · rw [show (j + 1).toNat = j.toNat + 1 by omega, show (-j).toNat = 0 by omega,
      show (-(j + 1)).toNat = 0 by omega, Nat.pow_succ]
    simp only [Nat.pow_zero, Nat.mul_one]
    rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]

/-! ## Moving powers of two across an inequality -/

theorem shift_le {X Y p r p' r' : Nat} (h : p + r' = p' + r) :
    X * 2 ^ p ≤ Y * 2 ^ r ↔ X * 2 ^ p' ≤ Y * 2 ^ r' := by
  have e1 : X * 2 ^ p * 2 ^ r' = X * 2 ^ p' * 2 ^ r := by
    rw [Nat.mul_assoc, ← Nat.pow_add, h, Nat.pow_add, Nat.mul_assoc]
  have e2 : Y * 2 ^ r * 2 ^ r' = Y * 2 ^ r' * 2 ^ r := Nat.mul_right_comm _ _ _
  rw [← Nat.mul_le_mul_right_iff (Nat.two_pow_pos r'), e1, e2,
    Nat.mul_le_mul_right_iff (Nat.two_pow_pos r)]

theorem shift_lt {X Y p r p' r' : Nat} (h : p + r' = p' + r) :
    X * 2 ^ p < Y * 2 ^ r ↔ X * 2 ^ p' < Y * 2 ^ r' := by
  have e1 : X * 2 ^ p * 2 ^ r' = X * 2 ^ p' * 2 ^ r := by
    rw [Nat.mul_assoc, ← Nat.pow_add, h, Nat.pow_add, Nat.mul_assoc]
  have e2 : Y * 2 ^ r * 2 ^ r' = Y * 2 ^ r' * 2 ^ r := Nat.mul_right_comm _ _ _
  rw [← Nat.mul_lt_mul_right (Nat.two_pow_pos r'), e1, e2,
    Nat.mul_lt_mul_right (Nat.two_pow_pos r)]

/-! ## Transferring bounds between two fractions with the same value -/

section cross
variable {A B N D : Nat}

theorem cross_lt (hB : 0 < B) (hD : 0 < D) (hx : A * D = B * N) {c d : Nat}
    (h : c * D < d * N) : c * B < d * A := by
  apply Nat.lt_of_mul_lt_mul_right (a := D)
  calc c * B * D = (c * D) * B := Nat.mul_right_comm _ _ _
    _ < (d * N) * B := Nat.mul_lt_mul_of_pos_right h hB
    _ = d * (B * N) := by rw [Nat.mul_assoc, Nat.mul_comm N B]
    _ = d * A * D := by rw [← hx, Nat.mul_assoc]

theorem cross_gt (hB : 0 < B) (hD : 0 < D) (hx : A * D = B * N) {c d : Nat}
    (h : d * N < c * D) : d * A < c * B := by
  apply Nat.lt_of_mul_lt_mul_right (a := D)
  calc d * A * D = d * (B * N) := by rw [Nat.mul_assoc, hx]
    _ = (d * N) * B := by rw [Nat.mul_comm B N, Nat.mul_assoc]
    _ < (c * D) * B := Nat.mul_lt_mul_of_pos_right h hB
    _ = c * B * D := Nat.mul_right_comm _ _ _

theorem cross_eq (hD : 0 < D) (hx : A * D = B * N) {c d : Nat}
    (h : c * D = d * N) : c * B = d * A := by
  apply Nat.eq_of_mul_eq_mul_right hD
  calc c * B * D = (c * D) * B := Nat.mul_right_comm _ _ _
    _ = (d * N) * B := by rw [h]
    _ = d * (B * N) := by rw [Nat.mul_assoc, Nat.mul_comm N B]
    _ = d * A * D := by rw [← hx, Nat.mul_assoc]

end cross

/-! ## `roundHalfEven` -/

theorem rhe_eq {A B r : Nat} (hB : 0 < B) (hr : 0 < r) (h1 : (2 * r - 1) * B < 2 * A)
    (h2 : 2 * A < (2 * r + 1) * B) : roundHalfEven A B = r := by
  have e1 : (2 * r - 1) * B = 2 * (r * B) - B := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
  have e2 : (2 * r + 1) * B = 2 * (r * B) + B := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have e4 : (r - 1) * B + B = r * B := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  have e5 : (r + 1) * B = r * B + B := by rw [Nat.add_mul, Nat.one_mul]
  have hrB : B ≤ r * B := Nat.le_mul_of_pos_left B hr
  rw [e1] at h1; rw [e2] at h2
  simp only [roundHalfEven, beq_iff_eq]
  rw [Nat.mod_def]
  by_cases h : r * B ≤ A
  · have hq : A / B = r := Nat.div_eq_of_lt_le h (by omega)
    rw [hq, Nat.mul_comm B r]
    repeat' split
    all_goals omega
  · have hq : A / B = r - 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.sub_add_cancel hr]; omega)
    rw [hq, Nat.mul_comm B (r - 1)]
    repeat' split
    all_goals omega

theorem rhe_tie {A B r : Nat} (hB : 0 < B) (h : 2 * A = (2 * r + 1) * B) :
    roundHalfEven A B = if r % 2 = 0 then r else r + 1 := by
  have e2 : (2 * r + 1) * B = 2 * (r * B) + B := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  have e5 : (r + 1) * B = r * B + B := by rw [Nat.add_mul, Nat.one_mul]
  rw [e2] at h
  have hq : A / B = r := Nat.div_eq_of_lt_le (by omega) (by omega)
  simp only [roundHalfEven, beq_iff_eq]
  rw [Nat.mod_def, hq, Nat.mul_comm B r]
  rw [if_neg (by omega), if_neg (by omega)]

theorem rhe_zero {A B : Nat} (h : 2 * A < B) : roundHalfEven A B = 0 := by
  have hq : A / B = 0 := Nat.div_eq_of_lt (by omega)
  have hm : A % B = A := Nat.mod_eq_of_lt (by omega)
  simp only [roundHalfEven, beq_iff_eq, hq, hm]
  rw [if_pos h]

theorem div_le_rhe (A B : Nat) : A / B ≤ roundHalfEven A B := by
  simp only [roundHalfEven, beq_iff_eq]
  repeat' split
  all_goals omega

/-! ## `floorLog2` -/

theorem atLeastTwoPow_iff (a b : Nat) (l : Int) :
    atLeastTwoPow a b l = true ↔ sB b l ≤ sA a l := by
  unfold atLeastTwoPow sA sB
  by_cases h : 0 ≤ l
  · rw [if_pos h, show (-l).toNat = 0 by omega]
    simp
  · rw [if_neg h, show l.toNat = 0 by omega]
    simp

theorem log2_bounds {n : Nat} (h : 0 < n) : 2 ^ n.log2 ≤ n ∧ n < 2 ^ (n.log2 + 1) :=
  ⟨Nat.log2_self_le (by omega), Nat.lt_log2_self⟩

theorem floorLog2_cases (a b : Nat) :
    (atLeastTwoPow a b ((a.log2 : Int) - b.log2) = true ∧
        floorLog2 a b = (a.log2 : Int) - b.log2) ∨
      (atLeastTwoPow a b ((a.log2 : Int) - b.log2) = false ∧
        floorLog2 a b = (a.log2 : Int) - b.log2 - 1) := by
  unfold floorLog2
  simp only []
  split
  · exact Or.inl ⟨‹_›, rfl⟩
  · rename_i h
    exact Or.inr ⟨by simpa using h, rfl⟩

/-- `floorLog2 a b = j + d` when `2^(j+d) ≤ a/b < 2^(j+d+1)`. -/
theorem floorLog2_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b) (j : Int) (d : Nat)
    (h1 : b * 2 ^ (d + j.toNat) ≤ a * 2 ^ (-j).toNat)
    (h2 : a * 2 ^ (-j).toNat < b * 2 ^ (d + 1 + j.toNat)) :
    floorLog2 a b = j + d := by
  obtain ⟨ha1, ha2⟩ := log2_bounds ha
  obtain ⟨hb1, hb2⟩ := log2_bounds hb
  have c1 : d + b.log2 + j.toNat < a.log2 + 1 + (-j).toNat := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    calc 2 ^ (d + b.log2 + j.toNat) = 2 ^ b.log2 * 2 ^ (d + j.toNat) := by
          rw [← Nat.pow_add]; congr 1; omega
      _ ≤ b * 2 ^ (d + j.toNat) := Nat.mul_le_mul_right _ hb1
      _ ≤ a * 2 ^ (-j).toNat := h1
      _ < 2 ^ (a.log2 + 1) * 2 ^ (-j).toNat :=
          Nat.mul_lt_mul_of_pos_right ha2 (Nat.two_pow_pos _)
      _ = _ := by rw [← Nat.pow_add]
  have c2 : a.log2 + (-j).toNat < b.log2 + 1 + (d + 1 + j.toNat) := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    calc 2 ^ (a.log2 + (-j).toNat) = 2 ^ a.log2 * 2 ^ (-j).toNat := Nat.pow_add _ _ _
      _ ≤ a * 2 ^ (-j).toNat := Nat.mul_le_mul_right _ ha1
      _ < b * 2 ^ (d + 1 + j.toNat) := h2
      _ < 2 ^ (b.log2 + 1) * 2 ^ (d + 1 + j.toNat) :=
          Nat.mul_lt_mul_of_pos_right hb2 (Nat.two_pow_pos _)
      _ = _ := by rw [← Nat.pow_add]
  rcases floorLog2_cases a b with ⟨hc, hf⟩ | ⟨hc, hf⟩
  · rw [atLeastTwoPow_iff] at hc
    unfold sA sB at hc
    rw [hf]
    -- not `l = j + d + 1`, since then `a/b ≥ 2^(j+d+1)`
    refine Classical.byContradiction fun hne => ?_
    have hl : (a.log2 : Int) - b.log2 = j + d + 1 := by omega
    have := (shift_le (X := b) (Y := a) (p := (((a.log2 : Int) - b.log2)).toNat)
      (r := (-((a.log2 : Int) - b.log2)).toNat) (p' := d + 1 + j.toNat) (r' := (-j).toNat)
      (by omega)).1 hc
    omega
  · rw [hf]
    have hc' : ¬ sB b ((a.log2 : Int) - b.log2) ≤ sA a ((a.log2 : Int) - b.log2) := by
      rw [← atLeastTwoPow_iff, hc]; simp
    unfold sA sB at hc'
    refine Classical.byContradiction fun hne => ?_
    have hl : (a.log2 : Int) - b.log2 = j + d := by omega
    exact hc' ((shift_le (by omega)).1 h1)

/-! ## The main rounding lemma -/

/-- The bit pattern for the quantum `2^k` and the integer significand `m` (as in
    `binary64Bits`), or `none` if it is infinite or NaN. -/
def b64pack (k : Int) (m : Nat) : Option Nat :=
  if (k + 1074).toNat * 2 ^ 52 + m < 0x7ff * 2 ^ 52 then
    some ((k + 1074).toNat * 2 ^ 52 + m)
  else none

/-- Rounding a 54-bit truncation `M` to 53 bits; `tie` says the value is exactly `M`
    (then `M` odd is a midpoint and goes to even). -/
def roundM (M : Nat) (tie : Bool) : Nat :=
  if tie = true ∧ M % 4 = 1 then (M - 1) / 2 else (M + M % 2) / 2

private theorem pow2_split (b : Nat) (d : Nat) (j : Int) :
    2 ^ d * sB b j = b * 2 ^ (d + j.toNat) := by
  unfold sB; rw [Nat.pow_add, Nat.mul_left_comm]

/-- **Rounding from a truncation.** Let `x = a / b` and `M` a 54-bit integer with
    `M - 1/4 < x / 2^(k-1) < M + 1`, and `x / 2^(k-1) ≥ M` if `M` is odd. Then the double
    nearest `x` has quantum `2^k` and significand `roundM M tie`, where `tie` says
    `x / 2^(k-1) = M` (for odd `M`). -/
theorem binary64Bits_of_trunc {a b : Nat} (ha : 0 < a) (hb : 0 < b) (k : Int) (M : Nat)
    (hk : -1074 ≤ k) (hM1 : 2 ^ 53 ≤ M) (hM2 : M < 2 ^ 54)
    (hL : (4 * M - 1) * sB b (k - 1) < 4 * sA a (k - 1))
    (hU : sA a (k - 1) < (M + 1) * sB b (k - 1))
    (hO : M % 2 = 1 → M * sB b (k - 1) ≤ sA a (k - 1)) :
    binary64Bits a b =
      b64pack k (roundM M (decide (M % 2 = 1 ∧ sA a (k - 1) = M * sB b (k - 1)))) := by
  have hadj := sA_sB_succ a b (k - 1)
  rw [show k - 1 + 1 = k by omega] at hadj
  have hBu : 0 < sB b (k - 1) := sB_pos hb _
  have hBk : 0 < sB b k := sB_pos hb _
  have hD : 0 < 2 * sB b (k - 1) := by omega
  -- `sA a k / sB b k = sA a (k-1) / (2 sB b (k-1))`
  have hx : sA a k * (2 * sB b (k - 1)) = sB b k * sA a (k - 1) := by
    rw [Nat.mul_comm (sB b k), hadj, Nat.mul_left_comm]
  have eL : (4 * M - 1) * sB b (k - 1) = 4 * (M * sB b (k - 1)) - sB b (k - 1) := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.mul_assoc]
  have eU : (M + 1) * sB b (k - 1) = M * sB b (k - 1) + sB b (k - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [eL] at hL; rw [eU] at hU
  have hMB : 2 ^ 53 * sB b (k - 1) ≤ M * sB b (k - 1) := Nat.mul_le_mul_right _ hM1
  -- products of a coefficient with `2 sB b (k-1)`
  have m2 : ∀ c, c * (2 * sB b (k - 1)) = 2 * (c * sB b (k - 1)) := fun c => by
    rw [Nat.mul_left_comm]
  have sub2 : ∀ c, 1 ≤ c → (c - 1) * sB b (k - 1) = c * sB b (k - 1) - sB b (k - 1) :=
    fun c _ => by rw [Nat.sub_mul, Nat.one_mul]
  have add1 : ∀ c, (c + 1) * sB b (k - 1) = c * sB b (k - 1) + sB b (k - 1) :=
    fun c => by rw [Nat.add_mul, Nat.one_mul]
  by_cases hbig : 2 ^ 53 * sB b (k - 1) ≤ sA a (k - 1)
  · -- the binade of `2^k`
    have hfl : floorLog2 a b = k + 52 := by
      have h1 := hbig
      rw [pow2_split] at h1
      have h2 : sA a (k - 1) < 2 ^ 54 * sB b (k - 1) := by
        have := Nat.mul_le_mul_right (sB b (k - 1)) (show M + 1 ≤ 2 ^ 54 by omega)
        rw [add1] at this; omega
      rw [pow2_split] at h2
      have := floorLog2_eq ha hb (k - 1) 53 h1 h2
      omega
    have hs : roundHalfEven (sA a k) (sB b k) =
        roundM M (decide (M % 2 = 1 ∧ sA a (k - 1) = M * sB b (k - 1))) := by
      unfold roundM
      rcases Nat.mod_two_eq_zero_or_one M with hp | hp
      · have hnt : ¬ (decide (M % 2 = 1 ∧ sA a (k - 1) = M * sB b (k - 1)) = true ∧
            M % 4 = 1) := by simp [hp]
        rw [if_neg hnt, hp, Nat.add_zero]
        apply rhe_eq hBk (by omega)
        · apply cross_lt hBk hD hx
          rw [show 2 * (M / 2) - 1 = M - 1 by omega, m2, sub2 M (by omega)]
          omega
        · apply cross_gt hBk hD hx
          rw [show 2 * (M / 2) + 1 = M + 1 by omega, m2, add1]
          omega
      · by_cases htie : sA a (k - 1) = M * sB b (k - 1)
        · have hdec : decide (M % 2 = 1 ∧ sA a (k - 1) = M * sB b (k - 1)) = true := by
            simp [hp, htie]
          rw [hdec]
          have := rhe_tie (A := sA a k) (r := (M - 1) / 2) hBk
            (cross_eq hD hx (c := 2 * ((M - 1) / 2) + 1) (d := 2) (by
              rw [show 2 * ((M - 1) / 2) + 1 = M by omega, m2, htie])).symm
          rw [this]
          by_cases h4 : M % 4 = 1
          · rw [if_pos (show (M - 1) / 2 % 2 = 0 by omega), if_pos ⟨rfl, h4⟩]
          · rw [if_neg (show ¬ (M - 1) / 2 % 2 = 0 by omega), if_neg (fun h => h4 h.2)]
            omega
        · have hdec : decide (M % 2 = 1 ∧ sA a (k - 1) = M * sB b (k - 1)) = false := by
            simp [hp, htie]
          rw [hdec, if_neg (by simp), hp]
          have hlt : M * sB b (k - 1) < sA a (k - 1) := by
            have := hO hp; omega
          apply rhe_eq hBk (by omega)
          · apply cross_lt hBk hD hx
            rw [show 2 * ((M + 1) / 2) - 1 = M by omega, m2]
            omega
          · apply cross_gt hBk hD hx
            rw [show 2 * ((M + 1) / 2) + 1 = (M + 1) + 1 by omega, m2, add1, add1]
            omega
    unfold binary64Bits b64pack
    simp only [hfl]
    rw [show max (k + 52 - 52) (-1074) = k by omega]
    rw [show roundHalfEven (a * 2 ^ (-k).toNat) (b * 2 ^ k.toNat) =
      roundHalfEven (sA a k) (sB b k) from rfl, hs]
  · -- just below `2^(k+52)`: then `M = 2^53`
    have hM : M = 2 ^ 53 := by
      refine Classical.byContradiction fun hne => ?_
      have := Nat.mul_le_mul_right (sB b (k - 1)) (show 2 ^ 53 + 1 ≤ M by omega)
      rw [add1] at this
      omega
    subst hM
    have hround : roundM (2 ^ 53)
        (decide (2 ^ 53 % 2 = 1 ∧ sA a (k - 1) = 2 ^ 53 * sB b (k - 1))) = 2 ^ 52 := by
      unfold roundM; simp
    rw [hround]
    have hfl : floorLog2 a b = k + 51 := by
      have h1 : 2 ^ 52 * sB b (k - 1) ≤ sA a (k - 1) := by omega
      rw [pow2_split] at h1
      have h2 : sA a (k - 1) < 2 ^ 53 * sB b (k - 1) := by omega
      rw [pow2_split] at h2
      have := floorLog2_eq ha hb (k - 1) 52 h1 h2
      omega
    unfold binary64Bits b64pack
    simp only [hfl]
    by_cases hk' : -1073 ≤ k
    · rw [show max (k + 51 - 52) (-1074) = k - 1 by omega]
      have hs : roundHalfEven (sA a (k - 1)) (sB b (k - 1)) = 2 ^ 53 := by
        apply rhe_eq hBu (by decide)
        · rw [show 2 * 2 ^ 53 - 1 = 2 ^ 54 - 1 by decide, sub2 _ (by decide)]
          omega
        · rw [show 2 * 2 ^ 53 + 1 = 2 ^ 54 + 1 by decide, add1]
          omega
      rw [show roundHalfEven (a * 2 ^ (-(k - 1)).toNat) (b * 2 ^ (k - 1).toNat) =
        roundHalfEven (sA a (k - 1)) (sB b (k - 1)) from rfl, hs, show (k - 1 + 1074).toNat * 2 ^ 52 + 2 ^ 53 = (k + 1074).toNat * 2 ^ 52 + 2 ^ 52
        by omega]
    · have hk2 : k = -1074 := by omega
      rw [show max (k + 51 - 52) (-1074) = k by omega]
      have hs : roundHalfEven (sA a k) (sB b k) = 2 ^ 52 := by
        apply rhe_eq hBk (by decide)
        · apply cross_lt hBk hD hx
          rw [show 2 * 2 ^ 52 - 1 = 2 ^ 53 - 1 by decide, m2, sub2 _ (by decide)]
          omega
        · apply cross_gt hBk hD hx
          rw [show 2 * 2 ^ 52 + 1 = 2 ^ 53 + 1 by decide, m2, add1]
          omega
      rw [show roundHalfEven (a * 2 ^ (-k).toNat) (b * 2 ^ k.toNat) =
        roundHalfEven (sA a k) (sB b k) from rfl, hs]

/-! ## Values below half the smallest subnormal, and values at least `2^1024` -/

theorem binary64Bits_tiny {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : 2 * (a * 2 ^ 1074) < b) :
    binary64Bits a b = some 0 := by
  obtain ⟨ha1, ha2⟩ := log2_bounds ha
  obtain ⟨hb1, hb2⟩ := log2_bounds hb
  have c : a.log2 + 1075 < b.log2 + 1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    calc 2 ^ (a.log2 + 1075) = 2 * (2 ^ a.log2 * 2 ^ 1074) := by
          rw [← Nat.pow_add, ← Nat.pow_succ']
      _ ≤ 2 * (a * 2 ^ 1074) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha1)
      _ < b := h
      _ < 2 ^ (b.log2 + 1) := hb2
  have hf : floorLog2 a b ≤ -1075 := by
    rcases floorLog2_cases a b with ⟨_, hf⟩ | ⟨_, hf⟩ <;> omega
  unfold binary64Bits
  simp only []
  rw [show max (floorLog2 a b - 52) (-1074) = -1074 by omega]
  rw [show (-(-1074 : Int)).toNat = 1074 by decide, show (-1074 : Int).toNat = 0 by decide,
    show ((-1074 : Int) + 1074).toNat = 0 by decide, Nat.pow_zero, Nat.mul_one,
    rhe_zero h]
  decide

theorem binary64Bits_huge {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : b * 2 ^ 1024 ≤ a) :
    binary64Bits a b = none := by
  obtain ⟨ha1, ha2⟩ := log2_bounds ha
  obtain ⟨hb1, hb2⟩ := log2_bounds hb
  have c : b.log2 + 1024 < a.log2 + 1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    calc 2 ^ (b.log2 + 1024) = 2 ^ b.log2 * 2 ^ 1024 := Nat.pow_add _ _ _
      _ ≤ b * 2 ^ 1024 := Nat.mul_le_mul_right _ hb1
      _ ≤ a := h
      _ < 2 ^ (a.log2 + 1) := ha2
  -- `f = floorLog2 a b ≥ 1024` and `b · 2^f ≤ a`
  have key : ∃ f : Nat, floorLog2 a b = f ∧ 1024 ≤ f ∧ b * 2 ^ f ≤ a := by
    rcases floorLog2_cases a b with ⟨hc, hf⟩ | ⟨hc, hf⟩
    · refine ⟨a.log2 - b.log2, by omega, by omega, ?_⟩
      rw [atLeastTwoPow_iff] at hc
      unfold sA sB at hc
      rw [show ((a.log2 : Int) - b.log2).toNat = a.log2 - b.log2 by omega,
        show (-((a.log2 : Int) - b.log2)).toNat = 0 by omega, Nat.pow_zero, Nat.mul_one] at hc
      exact hc
    · have hc' : ¬ sB b ((a.log2 : Int) - b.log2) ≤ sA a ((a.log2 : Int) - b.log2) := by
        rw [← atLeastTwoPow_iff, hc]; simp
      unfold sA sB at hc'
      rw [show ((a.log2 : Int) - b.log2).toNat = a.log2 - b.log2 by omega,
        show (-((a.log2 : Int) - b.log2)).toNat = 0 by omega, Nat.pow_zero,
        Nat.mul_one] at hc'
      have hne : a.log2 - b.log2 ≠ 1024 := fun he => by rw [he] at hc'; omega
      refine ⟨a.log2 - b.log2 - 1, by omega, by omega, ?_⟩
      calc b * 2 ^ (a.log2 - b.log2 - 1) ≤ 2 ^ (b.log2 + 1) * 2 ^ (a.log2 - b.log2 - 1) :=
            Nat.mul_le_mul_right _ (Nat.le_of_lt hb2)
        _ = 2 ^ a.log2 := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ a := ha1
  obtain ⟨f, hf, hf1, hf2⟩ := key
  unfold binary64Bits
  simp only [hf]
  rw [show max ((f : Int) - 52) (-1074) = ((f - 52 : Nat) : Int) by omega]
  have hs : 2 ^ 52 ≤ roundHalfEven (a * 2 ^ (-((f - 52 : Nat) : Int)).toNat)
      (b * 2 ^ ((f - 52 : Nat) : Int).toNat) := by
    rw [show (-((f - 52 : Nat) : Int)).toNat = 0 by omega,
      show ((f - 52 : Nat) : Int).toNat = f - 52 by omega, Nat.pow_zero, Nat.mul_one]
    refine Nat.le_trans ?_ (div_le_rhe _ _)
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hb (Nat.two_pow_pos _))]
    calc 2 ^ 52 * (b * 2 ^ (f - 52)) = b * 2 ^ f := by
          rw [Nat.mul_left_comm, ← Nat.pow_add]; congr 2; omega
      _ ≤ a := hf2
  rw [if_neg]
  have : 2046 ≤ (((f - 52 : Nat) : Int) + 1074).toNat := by omega
  have := Nat.mul_le_mul_right (2 ^ 52) this
  omega

theorem binary64Bits_lt {a b v : Nat} (h : binary64Bits a b = some v) : v < 0x7ff * 2 ^ 52 := by
  unfold binary64Bits at h
  simp only [] at h
  split at h
  · cases h; assumption
  · cases h

end SimdJson.Proofs.Float
