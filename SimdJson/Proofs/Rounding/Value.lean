import SimdJson.Spec.Binary64

/-!
# The value of a finite double, monotonicity, and nearness from the neighbours

* `value_uniform`: `binary64Value ((k + 1074) · 2^52 + s) = s · 2^k` for `k ≥ -1074`,
  `s ≤ 2^53`, and `s ≥ 2^52` or `k = -1074` (the uniform description in `Format/Tape.lean`,
  including the carry `s = 2^53`).
* `value_strictMono`: `binary64Value` is strictly increasing (on all naturals).
* `nearest_of_neighbors`: being at least as near as both neighbouring bit patterns (ties only
  when even) is enough for `IsNearestEven`.
* `nearest_unique'`: `IsNearestEven x` holds of at most one bit pattern.
-/

namespace SimdJson.Proofs.Rounding

open SimdJson.Format

theorem two_ne : (2 : Rat) ≠ 0 := by decide

theorem two_zpow_pos (k : Int) : 0 < (2 : Rat) ^ k := Rat.zpow_pos (by decide)

theorem two_zpow_succ (k : Int) : (2 : Rat) ^ (k + 1) = 2 * (2 : Rat) ^ k := by
  rw [Rat.zpow_add_one two_ne, Rat.mul_comm]

/-- **The uniform description of a finite double**: `bits = (k + 1074) · 2^52 + s`. -/
theorem value_uniform (k : Int) (s : Nat) (hk : -1074 ≤ k) (hs : s ≤ 2 ^ 53)
    (hn : 2 ^ 52 ≤ s ∨ k = -1074) :
    binary64Value ((k + 1074).toNat * 2 ^ 52 + s) = (s : Rat) * (2 : Rat) ^ k := by
  unfold binary64Value
  simp only []
  generalize hN : (k + 1074).toNat = N
  by_cases h1 : s < 2 ^ 52
  · have hk' : k = -1074 := by omega
    subst hk'
    have hN0 : N = 0 := by omega
    subst hN0
    rw [if_pos (by omega), show (0 * 2 ^ 52 + s) % 2 ^ 52 = s by omega]
  · by_cases h2 : s < 2 ^ 53
    · rw [if_neg (by omega), show (N * 2 ^ 52 + s) / 2 ^ 52 = N + 1 by omega,
        show (N * 2 ^ 52 + s) % 2 ^ 52 = s - 2 ^ 52 by omega,
        show 2 ^ 52 + (s - 2 ^ 52) = s by omega,
        show (((N + 1 : Nat) : Int) - 1075) = k by omega]
    · have hs' : s = 2 ^ 53 := by omega
      subst hs'
      rw [if_neg (by omega), show (N * 2 ^ 52 + 2 ^ 53) / 2 ^ 52 = N + 2 by omega,
        show (N * 2 ^ 52 + 2 ^ 53) % 2 ^ 52 = 0 by omega,
        show (((N + 2 : Nat) : Int) - 1075) = k + 1 by omega, two_zpow_succ]
      have : ((2 ^ 53 : Nat) : Rat) = 2 * ((2 ^ 52 + 0 : Nat) : Rat) := by
        rw [show (2 ^ 53 : Nat) = 2 * (2 ^ 52 + 0) by omega, Rat.natCast_mul]; rfl
      rw [this]
      grind

/-- Every natural is a bit pattern in uniform form with `s < 2^53`. -/
theorem decomp (m : Nat) : ∃ k : Int, ∃ s : Nat, -1074 ≤ k ∧ s < 2 ^ 53 ∧
    (2 ^ 52 ≤ s ∨ k = -1074) ∧ m = (k + 1074).toNat * 2 ^ 52 + s := by
  by_cases h : m < 2 ^ 52
  · exact ⟨-1074, m, by omega, by omega, Or.inr rfl, by simp⟩
  · refine ⟨((m / 2 ^ 52 : Nat) : Int) - 1075, 2 ^ 52 + m % 2 ^ 52, by omega, by omega,
      Or.inl (by omega), ?_⟩
    rw [show (((m / 2 ^ 52 : Nat) : Int) - 1075 + 1074).toNat = m / 2 ^ 52 - 1 by omega]
    omega

/-- Consecutive bit patterns differ by a power of two. -/
theorem value_step (m : Nat) : ∃ j : Int, binary64Value (m + 1) = binary64Value m + (2 : Rat) ^ j := by
  obtain ⟨k, s, hk, hs, hn, rfl⟩ := decomp m
  refine ⟨k, ?_⟩
  rw [Nat.add_assoc, value_uniform k (s + 1) hk (by omega) (by omega),
    value_uniform k s hk (by omega) hn, Rat.natCast_add]
  grind

theorem value_lt_succ (m : Nat) : binary64Value m < binary64Value (m + 1) := by
  obtain ⟨j, hj⟩ := value_step m
  have := two_zpow_pos j
  rw [hj]; grind

theorem value_strictMono {m n : Nat} (h : m < n) : binary64Value m < binary64Value n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have := value_lt_succ n
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · have := ih h'; grind
    · subst h'; exact this

theorem value_zero : binary64Value 0 = 0 := by
  have := value_uniform (-1074) 0 (by omega) (by omega) (Or.inr rfl)
  simpa using this

/-- Distance from `x` to the value of a bit pattern. -/
abbrev dist (x : Rat) (n : Nat) : Rat := (x - binary64Value n).abs

/-- If `|x - a| ≤ |x - b|` and `a < b` then `x < b`. -/
theorem lt_of_dist_le {x a b : Rat} (hab : a < b) (h : (x - a).abs ≤ (x - b).abs) : x < b := by
  simp only [Rat.abs] at h
  grind

theorem gt_of_dist_le {x a b : Rat} (hab : b < a) (h : (x - a).abs ≤ (x - b).abs) : b < x := by
  simp only [Rat.abs] at h
  grind

/-- **Nearest among all finite doubles from nearest among the two neighbours.** -/
theorem nearest_of_neighbors (x : Rat) (d : Nat) (hd : IsFiniteBits d)
    (hup : IsFiniteBits (d + 1) →
      dist x d < dist x (d + 1) ∨ (dist x d = dist x (d + 1) ∧ d % 2 = 0))
    (hdn : 0 < d →
      dist x d < dist x (d - 1) ∨ (dist x d = dist x (d - 1) ∧ d % 2 = 0)) :
    IsNearestEven x d := by
  refine ⟨hd, fun o ho hne => ?_⟩
  unfold IsFiniteBits at hd ho
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · -- `o < d`
    have hdn' := hdn (by omega)
    by_cases he : o = d - 1
    · subst he; exact hdn'
    · left
      have h1 : binary64Value o < binary64Value (d - 1) := value_strictMono (by omega)
      have h2 : binary64Value (d - 1) < binary64Value d := by
        have := value_lt_succ (d - 1); rwa [Nat.sub_add_cancel (by omega)] at this
      have hle : dist x d ≤ dist x (d - 1) := by
        rcases hdn' with h | h
        · grind
        · grind
      have hx := gt_of_dist_le h2 hle
      simp only [dist, Rat.abs] at hle ⊢
      grind
  · -- `o > d`
    have hup' := hup (by unfold IsFiniteBits; omega)
    by_cases he : o = d + 1
    · subst he; exact hup'
    · left
      have h1 : binary64Value (d + 1) < binary64Value o := value_strictMono (by omega)
      have h2 := value_lt_succ d
      have hle : dist x d ≤ dist x (d + 1) := by
        rcases hup' with h | h
        · grind
        · grind
      have hx := lt_of_dist_le h2 hle
      simp only [dist, Rat.abs] at hle ⊢
      grind

/-- **Uniqueness of the nearest double.** -/
theorem nearest_unique' (x : Rat) (a b : Nat) (ha : IsNearestEven x a)
    (hb : IsNearestEven x b) : a = b := by
  -- without loss of generality `a < b`
  suffices key : ∀ a b : Nat, a < b → IsNearestEven x a → IsNearestEven x b → False by
    rcases Nat.lt_trichotomy a b with h | h | h
    · exact (key a b h ha hb).elim
    · exact h
    · exact (key b a h hb ha).elim
  intro a b hab ha hb
  have hfa := ha.1
  have hfb := hb.1
  unfold IsFiniteBits at hfa hfb
  have h1 := ha.2 b hb.1 (by omega)
  have h2 := hb.2 a ha.1 (by omega)
  -- equal distances, both even
  have heq : dist x a = dist x b ∧ a % 2 = 0 ∧ b % 2 = 0 := by
    simp only [dist] at *
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · grind
    · grind
    · grind
    · exact ⟨h1.1, h1.2, h2.2⟩
  obtain ⟨hd, hpa, hpb⟩ := heq
  have hm : a + 1 < b := by omega
  have v1 := value_lt_succ a
  have v2 : binary64Value (a + 1) < binary64Value b := value_strictMono hm
  have h3 := ha.2 (a + 1) (by unfold IsFiniteBits; omega) (by omega)
  simp only [dist, Rat.abs] at hd h3
  grind

end SimdJson.Proofs.Rounding
