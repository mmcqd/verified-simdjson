import SimdJson.Proofs.Rounding.Bits

/-!
# `binary64Bits` returns the nearest double, and overflows exactly at the threshold

* `bits_nearest`: if the bit pattern `bitsOf a b` is finite, it is `IsNearestEven (a / b)`
  (via `nearest_of_neighbors`: the upper neighbour is at least `t` above `s·t`, the lower one at
  least `t` below, except just above a power of two, where `a / b ≥ s·t` anyway).
* `bits_overflow`, `bits_below`: the bit pattern is infinite iff `a / b ≥ overflowThreshold`.
-/

namespace SimdJson.Proofs.Rounding

open SimdJson.Format

theorem bits_nearest {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hfin : bitsOf a b < 0x7ff * 2 ^ 52) :
    IsNearestEven ((a : Rat) / b) (bitsOf a b) := by
  obtain ⟨r1, r2, r3⟩ := round_core (a := a) hb
  obtain ⟨-, g2⟩ := range_core ha hb
  obtain ⟨sb1, sb2⟩ := sig_bounds ha hb
  have hk := kq_ge a b
  have hv : binary64Value (bitsOf a b) = (sig a b : Rat) * (2 : Rat) ^ kq a b :=
    value_uniform _ _ hk sb1 sb2
  have hpar : bitsOf a b % 2 = sig a b % 2 := by unfold bitsOf; omega
  have ht := two_zpow_pos (kq a b)
  -- the upper neighbour
  have hup : (sig a b : Rat) * (2 : Rat) ^ kq a b + (2 : Rat) ^ kq a b ≤
      binary64Value (bitsOf a b + 1) := by
    by_cases hs : sig a b < 2 ^ 53
    · rw [show bitsOf a b + 1 = (kq a b + 1074).toNat * 2 ^ 52 + (sig a b + 1) by
          unfold bitsOf; omega,
        value_uniform _ _ hk (by omega) (by omega), Rat.natCast_add]
      push_cast
      grind
    · have hs' : sig a b = 2 ^ 53 := by omega
      rw [show bitsOf a b + 1 = (kq a b + 1 + 1074).toNat * 2 ^ 52 + (2 ^ 52 + 1) by
          unfold bitsOf; omega,
        value_uniform _ _ (by omega) (by omega) (Or.inl (by omega)), two_zpow_succ, hs']
      push_cast
      grind
  -- the lower neighbour
  have hdn : 0 < bitsOf a b →
      binary64Value (bitsOf a b - 1) + (2 : Rat) ^ kq a b ≤
        (sig a b : Rat) * (2 : Rat) ^ kq a b ∨
      (binary64Value (bitsOf a b - 1) < (sig a b : Rat) * (2 : Rat) ^ kq a b ∧
        (sig a b : Rat) * (2 : Rat) ^ kq a b ≤ (a : Rat) / b) := by
    intro hpos
    obtain ⟨s', hs'⟩ : ∃ s', sig a b = s' + 1 := by
      refine ⟨sig a b - 1, ?_⟩
      have : sig a b ≠ 0 := by
        intro h0
        have hk' : kq a b = -1074 := by omega
        unfold bitsOf at hpos; rw [h0, hk'] at hpos; simp at hpos
      omega
    by_cases hc : 2 ^ 52 ≤ s' ∨ kq a b = -1074
    · left
      rw [show bitsOf a b - 1 = (kq a b + 1074).toNat * 2 ^ 52 + s' by unfold bitsOf; omega,
        value_uniform _ _ hk (by omega) hc, hs', Rat.natCast_add]
      push_cast
      grind
    · right
      have hk' : kq a b ≠ -1074 := by omega
      have hsig : sig a b = 2 ^ 52 := by omega
      refine ⟨?_, ?_⟩
      · rw [← hv]
        have := value_lt_succ (bitsOf a b - 1)
        rwa [Nat.sub_add_cancel hpos] at this
      · have := g2 hk'
        rw [hsig]; push_cast
        exact this
  apply nearest_of_neighbors
  · exact hfin
  · intro _
    simp only [dist]
    rw [hv, hpar]
    generalize binary64Value (bitsOf a b + 1) = w at *
    generalize (2 : Rat) ^ kq a b = t at *
    generalize (a : Rat) / b = X at *
    generalize ((sig a b : Nat) : Rat) = S at *
    simp only [Rat.abs]
    grind
  · intro hpos
    have hdn := hdn hpos
    simp only [dist]
    rw [hv, hpar]
    generalize binary64Value (bitsOf a b - 1) = w at *
    generalize (2 : Rat) ^ kq a b = t at *
    generalize (a : Rat) / b = X at *
    generalize ((sig a b : Nat) : Rat) = S at *
    simp only [Rat.abs]
    grind

/-- `overflowThreshold = 2^54 · 2^970 - 2^970`, with `2^970` kept symbolic. -/
theorem threshold_eq :
    overflowThreshold = (2 : Rat) ^ (54 : Nat) * (2 : Rat) ^ (970 : Int) - (2 : Rat) ^ (970 : Int) := by
  have e1 : (2 : Rat) ^ (1024 : Nat) = (2 : Rat) ^ ((1024 : Nat) : Int) :=
    (Rat.zpow_natCast 2 1024).symm
  have e2 : ((1024 : Nat) : Int) = (970 : Int) + ((54 : Nat) : Int) := by omega
  have e3 : (2 : Rat) ^ (970 : Nat) = (2 : Rat) ^ ((970 : Nat) : Int) :=
    (Rat.zpow_natCast 2 970).symm
  have e4 : ((970 : Nat) : Int) = (970 : Int) := rfl
  unfold overflowThreshold
  rw [e1, e2, zpow_add_nat, e3, e4]

theorem threshold_pos : 0 < overflowThreshold := by
  rw [threshold_eq]
  have := two_zpow_pos 970
  generalize (2 : Rat) ^ (970 : Int) = T at *
  grind

theorem zpow_971 : (2 : Rat) ^ (971 : Int) = 2 * (2 : Rat) ^ (970 : Int) := by
  rw [show (971 : Int) = 970 + 1 by omega, two_zpow_succ]

theorem zpow_972 : (2 : Rat) ^ (972 : Int) = 4 * (2 : Rat) ^ (970 : Int) := by
  rw [show (972 : Int) = 970 + 1 + 1 by omega, two_zpow_succ, two_zpow_succ]
  grind

theorem bits_overflow {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : ¬ bitsOf a b < 0x7ff * 2 ^ 52) : overflowThreshold ≤ (a : Rat) / b := by
  obtain ⟨r1, -, -⟩ := round_core (a := a) hb
  obtain ⟨-, g2⟩ := range_core ha hb
  obtain ⟨sb1, sb2⟩ := sig_bounds ha hb
  unfold bitsOf at h
  rw [threshold_eq]
  have hT := two_zpow_pos 970
  by_cases h972 : 972 ≤ kq a b
  · have g2 := g2 (by omega)
    have := zpow_le_zpow h972
    rw [zpow_972] at this
    generalize (2 : Rat) ^ kq a b = t at *
    generalize (2 : Rat) ^ (970 : Int) = T at *
    grind
  · have hk : kq a b = 971 := by omega
    have hs : sig a b = 2 ^ 53 := by
      rw [hk] at h; omega
    rw [hk, zpow_971, hs] at r1
    push_cast at r1
    generalize (2 : Rat) ^ (970 : Int) = T at *
    grind

theorem bits_below {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (h : bitsOf a b < 0x7ff * 2 ^ 52) : (a : Rat) / b < overflowThreshold := by
  obtain ⟨-, r2, r3⟩ := round_core (a := a) hb
  obtain ⟨g1, g2⟩ := range_core ha hb
  obtain ⟨sb1, sb2⟩ := sig_bounds ha hb
  have hk0 := kq_ge a b
  unfold bitsOf at h
  rw [threshold_eq]
  have hT := two_zpow_pos 970
  by_cases h970 : kq a b ≤ 970
  · have := zpow_le_zpow h970
    generalize (2 : Rat) ^ kq a b = t at *
    generalize (2 : Rat) ^ (970 : Int) = T at *
    grind
  · have hk : kq a b = 971 := by
      refine Classical.byContradiction fun hne => ?_
      have := sb2.resolve_right (by omega)
      have : 2046 ≤ (kq a b + 1074).toNat := by omega
      omega
    have hs : sig a b < 2 ^ 53 := by rw [hk] at h; omega
    rw [hk, zpow_971] at r2 r3
    generalize (2 : Rat) ^ (970 : Int) = T at *
    generalize (a : Rat) / b = X at *
    by_cases hodd : sig a b = 2 ^ 53 - 1
    · rw [hodd] at r2 r3
      rw [show (2 ^ 53 - 1 : Nat) = 9007199254740991 from rfl, Rat.natCast_ofNat] at r2 r3
      have : ¬ (9007199254740991 % 2 = 0) := by decide
      grind
    · have hle : ((sig a b : Nat) : Rat) ≤ ((2 ^ 53 - 2 : Nat) : Rat) :=
        Rat.natCast_le_natCast.2 (by omega)
      rw [show (2 ^ 53 - 2 : Nat) = 9007199254740990 from rfl, Rat.natCast_ofNat] at hle
      have := Rat.mul_le_mul_of_nonneg_right hle (Rat.le_of_lt hT)
      generalize ((sig a b : Nat) : Rat) = S at *
      grind

end SimdJson.Proofs.Rounding
