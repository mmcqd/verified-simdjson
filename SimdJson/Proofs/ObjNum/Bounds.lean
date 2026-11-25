import SimdJson.Proofs.NumMant.MantLong
import SimdJson.Proofs.NumFrac.MantFracLong
import SimdJson.Proofs.NumMant.DecVal

/-!
# Numbers in objects: bounds on the mantissa phase's results

What the tails need about `fastMant`'s results that the frozen mantissa lemmas do not export:
the significands fit (`< 10^18`, `< 10^14` with `1 ≤ f ≤ 13` for Clinger, `< 10^19`), and the
position `q` after the mantissa is at most 22 bytes after the number's start.
-/

/- Copied from `ArrNum/Bounds.lean` (prefix `an_` renamed `on_`). -/
namespace SimdJson.Stage2

open SimdJson.Spec
open SimdJson.Model.Stage2 (digitRun decVal digitVal fastMant Mant)
open SimdJson.Stage2.NumMant (digStart fastMant_fold digitRun_le digitRun_digit decVal_add mant_fail
  mant_int mantL_fail mantL_generic mantL_int)
open SimdJson.Stage2.NumFrac (mantS_fail mantS_frac mantFL_generic mantFL_fail mantFL_frac)

theorem on_digitVal_le {b : UInt8} (h : isDigit b = true) : digitVal b ≤ 9 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [digitVal]
  have h1 : b.toNat ≤ 0x39 := by
    have := h.2; rw [UInt8.le_iff_toNat_le] at this; simpa using this
  omega

theorem on_decVal_lt (rd : Nat → UInt8) (a : Nat) :
    ∀ n, (∀ j, j < n → isDigit (rd (a + j)) = true) → decVal rd a n < 10 ^ n := by
  intro n
  induction n with
  | zero => intro _; simp [decVal]
  | succ n ih =>
    intro h
    rw [decVal_add, Nat.pow_succ]
    have h1 := ih (fun j hj => h j (by omega))
    have hd := on_digitVal_le (h n (by omega))
    have e : decVal rd (a + n) 1 = digitVal (rd (a + n)) := by
      simp [decVal]
    rw [e]
    have := Nat.mul_le_mul_right 10 (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    omega

theorem on_comb_lt (x y m n : Nat) (hx : x < 10 ^ m) (hy : y < 10 ^ n) :
    x * 10 ^ n + y < 10 ^ (m + n) := by
  rw [Nat.pow_add]
  have := Nat.mul_le_mul_right (10 ^ n) (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at this
  omega

theorem on_pow_le {m n : Nat} (h : m ≤ n) : 10 ^ m ≤ 10 ^ n :=
  Nat.pow_le_pow_right (by decide) h

theorem on_digStart_le (rd : Nat → UInt8) (p : Nat) : digStart rd p ≤ p + 1 := by
  unfold digStart; split <;> omega

/-- **The leaves of `fastMant`**, with the facts on the path to each. -/
theorem on_mant_tree (rd : Nat → UInt8) (p : Nat) (P : Mant → Prop)
    (hfail : P .fail) (hgen : P .generic)
    (hintL : ∀ D il2, D = digStart rd p → digitRun rd D 16 = 16 → rd D ≠ 0x30 →
      digitRun rd (D + 16) 16 = il2 → il2 ≤ 2 →
      P (.int (decVal rd D (16 + il2)) (D + 16 + il2)))
    (hintS : ∀ D il, D = digStart rd p → digitRun rd D 16 = il → 1 ≤ il → il < 16 →
      (rd D = 0x30 → il = 1) → P (.int (decVal rd D il) (D + il)))
    (hfracS : ∀ D il fl, D = digStart rd p → digitRun rd D 16 = il → 1 ≤ il → il < 16 →
      (rd D = 0x30 → il = 1) → digitRun rd (D + il + 1) (15 - il) = fl → 1 ≤ fl →
      fl < 15 - il →
      P (.frac false (decVal rd D il * 10 ^ fl + decVal rd (D + il + 1) fl) fl (D + il + 1 + fl)))
    (hfracL : ∀ D il il2, D = digStart rd p → digitRun rd D 16 = il → 1 ≤ il → il < 16 →
      (rd D = 0x30 → il = 1) → digitRun rd (D + il + 1) (15 - il) = 15 - il →
      digitRun rd (D + 16) 16 = il2 → il2 ≠ 16 →
      ¬ (if rd D = 0x30 then 21 else 20) < 16 + il2 → 16 + il2 - il - 1 ≠ 0 →
      P (.frac true (decVal rd D il * 10 ^ (16 + il2 - il - 1) +
        decVal rd (D + il + 1) (16 + il2 - il - 1)) (16 + il2 - il - 1) (D + 16 + il2))) :
    P (fastMant rd p) := by
  have hl1 := digitRun_le rd (digStart rd p) 16
  by_cases h16 : digitRun rd (digStart rd p) 16 = 16
  · by_cases h0 : rd (digStart rd p) = 0x30
    · rw [mantL_fail rd p h16 h0]; exact hfail
    · by_cases hg : digitRun rd (digStart rd p + 16) 16 = 16 ∨
          rd (digStart rd p + 16 + digitRun rd (digStart rd p + 16) 16) = 0x2e ∨
          2 < digitRun rd (digStart rd p + 16) 16
      · rw [mantL_generic rd p h16 h0 hg]; exact hgen
      · have hl2 := digitRun_le rd (digStart rd p + 16) 16
        have h2 : digitRun rd (digStart rd p + 16) 16 ≤ 2 :=
          Nat.le_of_not_lt (fun h => hg (Or.inr (Or.inr h)))
        rw [mantL_int rd p h16 h0 h2 (fun h => hg (Or.inr (Or.inl h)))]
        exact hintL _ _ rfl h16 h0 rfl h2
  · have hlt : digitRun rd (digStart rd p) 16 < 16 := by omega
    by_cases hz : digitRun rd (digStart rd p) 16 = 0 ∨
        (rd (digStart rd p) = 0x30 ∧ 1 < digitRun rd (digStart rd p) 16)
    · rw [mant_fail rd p hlt hz]; exact hfail
    · have h1 : 1 ≤ digitRun rd (digStart rd p) 16 :=
        Nat.pos_of_ne_zero (fun h => hz (Or.inl h))
      have hz' : rd (digStart rd p) = 0x30 → digitRun rd (digStart rd p) 16 = 1 := fun h =>
        Nat.le_antisymm (Nat.le_of_not_lt (fun hc => hz (Or.inr ⟨h, hc⟩))) h1
      by_cases hd : rd (digStart rd p + digitRun rd (digStart rd p) 16) = 0x2e
      · have hfl := digitRun_le rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
          (15 - digitRun rd (digStart rd p) 16)
        by_cases hfull : digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
            (15 - digitRun rd (digStart rd p) 16) = 15 - digitRun rd (digStart rd p) 16
        · by_cases hg : digitRun rd (digStart rd p + 16) 16 = 16 ∨
              (if rd (digStart rd p) = 0x30 then 21 else 20) <
                16 + digitRun rd (digStart rd p + 16) 16
          · rw [mantFL_generic rd p _ _ _ rfl rfl rfl h1 hlt hz' hd hfull hg]; exact hgen
          · have h16' : digitRun rd (digStart rd p + 16) 16 ≠ 16 := fun h => hg (Or.inl h)
            have hm : ¬ (if rd (digStart rd p) = 0x30 then 21 else 20) <
                16 + digitRun rd (digStart rd p + 16) 16 := fun h => hg (Or.inr h)
            by_cases hf : 16 + digitRun rd (digStart rd p + 16) 16 - digitRun rd (digStart rd p) 16
                - 1 = 0
            · rw [mantFL_fail rd p _ _ _ rfl rfl rfl h1 hlt hz' hd hfull h16' hm hf]; exact hfail
            · rw [mantFL_frac rd p _ _ _ rfl rfl rfl h1 hlt hz' hd hfull h16' hm hf]
              exact hfracL _ _ _ rfl rfl h1 hlt hz' hfull rfl h16' hm hf
        · by_cases hf0 : digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
              (15 - digitRun rd (digStart rd p) 16) = 0
          · rw [mantS_fail rd p h1 hlt hz' hd (by omega) hf0]; exact hfail
          · rw [mantS_frac rd p h1 hlt hz' hd (by omega) (by omega)]
            exact hfracS _ _ _ rfl rfl h1 hlt hz' rfl (by omega) (by omega)
      · rw [mant_int rd p h1 hlt hz' hd]; exact hintS _ _ rfl rfl h1 hlt hz'

/-- The integer mantissa. -/
theorem on_mant_int (rd : Nat → UInt8) (p v q : Nat) (h : fastMant rd p = .int v q) :
    v < 10 ^ 18 ∧ q ≤ p + 19 := by
  have hD := on_digStart_le rd p
  revert h
  refine on_mant_tree rd p (fun m => m = .int v q → v < 10 ^ 18 ∧ q ≤ p + 19)
    (fun h => by cases h) (fun h => by cases h) ?_ ?_ (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
  · intro D il2 hDe h16 _ hil2 h2 h
    cases h
    subst hDe
    have hdig : ∀ j, j < 16 + il2 → isDigit (rd (digStart rd p + j)) = true := by
      intro j hj
      by_cases hj16 : j < 16
      · exact digitRun_digit rd _ 16 j (by omega)
      · have := digitRun_digit rd (digStart rd p + 16) 16 (j - 16) (by omega)
        rwa [show digStart rd p + 16 + (j - 16) = digStart rd p + j by omega] at this
    exact ⟨Nat.lt_of_lt_of_le (on_decVal_lt rd _ _ hdig) (on_pow_le (by omega)), by omega⟩
  · intro D il hDe hil h1 hlt _ h
    cases h
    subst hDe
    have hdig : ∀ j, j < il → isDigit (rd (digStart rd p + j)) = true := by
      rw [← hil]; exact digitRun_digit rd _ 16
    exact ⟨Nat.lt_of_lt_of_le (on_decVal_lt rd _ _ hdig) (on_pow_le (by omega)), by omega⟩

/-- The short fraction mantissa (Clinger's range). -/
theorem on_mant_fracS (rd : Nat → UInt8) (p sig f q : Nat)
    (h : fastMant rd p = .frac false sig f q) :
    sig < 10 ^ 14 ∧ 1 ≤ f ∧ f ≤ 13 ∧ q ≤ p + 16 := by
  have hD := on_digStart_le rd p
  revert h
  refine on_mant_tree rd p (fun m => m = .frac false sig f q →
      sig < 10 ^ 14 ∧ 1 ≤ f ∧ f ≤ 13 ∧ q ≤ p + 16)
    (fun h => by cases h) (fun h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ h => by cases h) ?_
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
  intro D il fl hDe hil h1 hlt _ hfl hf1 hf2 h
  injection h with _ e1 e2 e3
  subst e1 e2 e3
  subst hDe
  have d1 := on_decVal_lt rd (digStart rd p) il (by rw [← hil]; exact digitRun_digit rd _ 16)
  have d2 := on_decVal_lt rd (digStart rd p + il + 1) fl
    (by rw [← hfl]; exact digitRun_digit rd _ (15 - il))
  exact ⟨Nat.lt_of_lt_of_le (on_comb_lt _ _ _ _ d1 d2) (on_pow_le (by omega)),
    hf1, by omega, by omega⟩

/-- The long fraction mantissa. -/
theorem on_mant_fracL (rd : Nat → UInt8) (p sig f q : Nat)
    (h : fastMant rd p = .frac true sig f q) :
    sig < 10 ^ 19 ∧ 1 ≤ f ∧ f ≤ 20 ∧ q ≤ p + 22 := by
  have hD := on_digStart_le rd p
  revert h
  refine on_mant_tree rd p (fun m => m = .frac true sig f q →
      sig < 10 ^ 19 ∧ 1 ≤ f ∧ f ≤ 20 ∧ q ≤ p + 22)
    (fun h => by cases h) (fun h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h) ?_
  intro D il il2 hDe hil h1 hlt hz hfull hil2 h16 hm hf h
  cases h
  subst hDe
  have hl2 := digitRun_le rd (digStart rd p + 16) 16
  have hdf : ∀ j, j < 16 + il2 - il - 1 →
      isDigit (rd (digStart rd p + il + 1 + j)) = true := by
    intro j hj
    by_cases hj1 : j < 15 - il
    · have := digitRun_digit rd (digStart rd p + il + 1) (15 - il) j (by omega)
      exact this
    · have := digitRun_digit rd (digStart rd p + 16) 16 (j - (15 - il)) (by omega)
      rwa [show digStart rd p + 16 + (j - (15 - il)) = digStart rd p + il + 1 + j by omega] at this
  have d2 := on_decVal_lt rd (digStart rd p + il + 1) _ hdf
  have d1 := on_decVal_lt rd (digStart rd p) il (by rw [← hil]; exact digitRun_digit rd _ 16)
  by_cases hd0 : rd (digStart rd p) = 0x30
  · have hil1 : il = 1 := hz hd0
    rw [if_pos hd0] at hm
    subst hil1
    have e0 : decVal rd (digStart rd p) 1 = 0 := by simp [decVal, digitVal, hd0]
    rw [e0, Nat.zero_mul, Nat.zero_add]
    exact ⟨Nat.lt_of_lt_of_le d2 (on_pow_le (by omega)), by omega, by omega, by omega⟩
  · rw [if_neg hd0] at hm
    refine ⟨Nat.lt_of_lt_of_le (on_comb_lt _ _ _ _ d1 d2) (on_pow_le (by omega)),
      by omega, by omega, by omega⟩

end SimdJson.Stage2
