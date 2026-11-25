import SimdJson.Format.Tape

/-!
# Basic facts about `binary64Bits`

A copy of the generic lemmas of `SimdJson/Proofs/Float/Round.lean` that the exact fallback's
proof uses (`floorLog2`, `roundHalfEven`, the two extreme cases), kept here so that this proof
does not depend on that module's ongoing changes.
-/

namespace SimdJson.Proofs.Fallback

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

end SimdJson.Proofs.Fallback
