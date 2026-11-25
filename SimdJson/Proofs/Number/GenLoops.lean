import SimdJson.Proofs.Number.Spec

/-!
# The generic parser's loops

`genInt`, `genFrac` and `expDigits` each run over the digit run `digs inp i`; after the loop the
position is the end of the run and the accumulators are a function of the digits.
-/

namespace SimdJson.Proofs.Number

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

theorem digit_le {b : UInt8} (h : isDigit b = true) : 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 := by
  simp [isDigit] at h
  exact ⟨h.1, h.2⟩

theorem digitVal_eq (b : UInt8) : digitVal b = b.toNat - 0x30 := rfl

theorem dv_ge (X : Nat) (D : List UInt8) : X ≤ dv X D := by
  rw [dv_eq]
  have : 1 ≤ 10 ^ D.length := Nat.pow_pos (by decide)
  have := Nat.mul_le_mul_left X this
  omega

/-! ## `genInt` -/

theorem genInt_eq (inp : Input) : ∀ (fuel i T : Nat), inp.bytes.size - i ≤ fuel →
    genInt inp fuel i (T % 2 ^ 64) (decide (2 ^ 64 ≤ T)) =
      (i + (digs inp i).length, dv T (digs inp i) % 2 ^ 64, decide (2 ^ 64 ≤ dv T (digs inp i)))
  | 0, i, T, h => by
    rw [digs_nil inp (by omega)]; rfl
  | fuel + 1, i, T, h => by
    by_cases hc : i < inp.bytes.size ∧ isDigit (byte inp i) = true
    · have hd := digit_le hc.2
      simp only [genInt, hc.1, hc.2, decide_true, Bool.and_true, ite_true]
      have e1 : (T % 2 ^ 64 * 10 + digitVal (byte inp i)) % 2 ^ 64 =
          (10 * T + ((byte inp i).toNat - 0x30)) % 2 ^ 64 := by rw [digitVal_eq]; omega
      have e2 : (decide (2 ^ 64 ≤ T) || decide (2 ^ 64 ≤ T % 2 ^ 64 * 10 + digitVal (byte inp i))) =
          decide (2 ^ 64 ≤ 10 * T + ((byte inp i).toNat - 0x30)) := by
        rw [digitVal_eq]
        by_cases hT : 2 ^ 64 ≤ T
        · simp [hT]; omega
        · have : T % 2 ^ 64 = T := Nat.mod_eq_of_lt (by omega)
          simp [hT, this]; omega
      rw [e1, e2, genInt_eq inp fuel (i + 1) _ (by omega), digs_cons inp hc.1 hc.2, dv_cons]
      simp [Nat.add_assoc, Nat.add_comm 1]
    · rw [digs_nil inp hc]
      have : (decide (i < inp.bytes.size) && isDigit (byte inp i)) = false := by
        by_cases hi : i < inp.bytes.size
        · simpa [hi] using hc
        · simp [hi]
      simp only [genInt, this]; rfl

/-! ## `genFrac` -/

/-- What `genFrac` keeps, for the digits so far with value `V` of which `F` are fraction digits:
    with `cnt ≤ 19`, `sig` has at most `cnt` digits and `V = sig · 10^(fe + F)`, where
    `fe + F > 0` (trailing zeros dropped) only once 19 digits are kept. -/
def FracInv (V F sig : Nat) (fe : Int) (cnt : Nat) : Prop :=
  cnt ≤ 20 ∧ (cnt ≤ 19 → sig < 10 ^ cnt ∧ (cnt = 0 → sig = 0) ∧
    ∃ z : Nat, fe + F = z ∧ V = sig * 10 ^ z ∧ (cnt < 19 → z = 0))

theorem pow10_19_lt : 10 ^ 19 < 2 ^ 64 := by decide

/-- One digit of `genFrac`. -/
def fracStep (sig : Nat) (fe : Int) (cnt d : Nat) : Nat × Int × Nat :=
  if 19 ≤ cnt then (sig, fe, if d == 0 then cnt else 20)
  else if cnt == 0 then (if d == 0 then (sig, fe - 1, 0) else (d, fe - 1, 1))
  else ((sig * 10 + d) % 2 ^ 64, fe - 1, cnt + 1)

theorem genFrac_step (inp : Input) (fuel i sig : Nat) (fe : Int) (cnt : Nat)
    (hc : i < inp.bytes.size ∧ isDigit (byte inp i) = true) :
    genFrac inp (fuel + 1) i sig fe cnt =
      genFrac inp fuel (i + 1) (fracStep sig fe cnt (digitVal (byte inp i))).1
        (fracStep sig fe cnt (digitVal (byte inp i))).2.1
        (fracStep sig fe cnt (digitVal (byte inp i))).2.2 := by
  simp only [genFrac, hc.1, hc.2, decide_true, Bool.and_true, ite_true, fracStep]
  by_cases h19 : 19 ≤ cnt
  · simp [h19]
  · by_cases h0 : cnt = 0
    · subst h0
      by_cases hd : digitVal (byte inp i) = 0 <;> simp [hd]
    · simp [h19, h0]

theorem fracStep_inv (V F sig : Nat) (fe : Int) (cnt d : Nat) (hd : d ≤ 9)
    (hI : FracInv V F sig fe cnt) :
    FracInv (10 * V + d) (F + 1) (fracStep sig fe cnt d).1 (fracStep sig fe cnt d).2.1
      (fracStep sig fe cnt d).2.2 := by
  obtain ⟨hc20, hI⟩ := hI
  unfold fracStep
  by_cases h19 : 19 ≤ cnt
  · simp only [h19, ite_true]
    by_cases hd0 : d = 0
    · subst hd0
      simp only [beq_self_eq_true, ite_true]
      refine ⟨hc20, fun hc19 => ?_⟩
      obtain ⟨hs, _, z, hz, hV, _⟩ := hI hc19
      refine ⟨hs, by omega, z + 1, by omega, ?_, by omega⟩
      rw [hV, Nat.pow_succ, Nat.add_zero, Nat.mul_comm 10, Nat.mul_assoc]
    · have : (d == 0) = false := by simpa using hd0
      simp only [this, Bool.false_eq_true, ite_false]
      exact ⟨by decide, fun h => by omega⟩
  · simp only [h19, ite_false]
    obtain ⟨hs, h0, z, hz, hV, hz0⟩ := hI (by omega)
    have hz0 := hz0 (by omega)
    subst hz0
    simp only [Nat.pow_zero, Nat.mul_one] at hV
    rw [hV]
    by_cases hcnt : cnt = 0
    · have hs0 := h0 hcnt
      subst hcnt; rw [hs0]
      simp only [beq_self_eq_true, ite_true]
      by_cases hd0 : d = 0
      · subst hd0
        simp only [beq_self_eq_true, ite_true]
        exact ⟨by decide, fun _ => ⟨by decide, fun _ => rfl, 0, by omega, by simp, fun _ => rfl⟩⟩
      · have : (d == 0) = false := by simpa using hd0
        simp only [this, Bool.false_eq_true, ite_false]
        exact ⟨by decide, fun _ => ⟨(by rw [Nat.pow_one]; omega), (fun h => absurd h (by decide)),
          0, by omega, by simp, fun _ => rfl⟩⟩
    · have : (cnt == 0) = false := by simpa using hcnt
      simp only [this, Bool.false_eq_true, ite_false]
      have hlt : sig * 10 + d < 10 ^ (cnt + 1) := by rw [Nat.pow_succ]; omega
      have hle : 10 ^ (cnt + 1) ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
      have hmod : (sig * 10 + d) % 2 ^ 64 = sig * 10 + d :=
        Nat.mod_eq_of_lt (by have := pow10_19_lt; omega)
      rw [hmod]
      exact ⟨by omega, fun _ => ⟨hlt, (fun h => absurd h (by omega)), 0, by omega,
        by simp [Nat.mul_comm], fun _ => rfl⟩⟩

theorem genFrac_inv (inp : Input) : ∀ (fuel i sig : Nat) (fe : Int) (cnt V F : Nat),
    inp.bytes.size - i ≤ fuel → FracInv V F sig fe cnt →
    (genFrac inp fuel i sig fe cnt).1 = i + (digs inp i).length ∧
      FracInv (dv V (digs inp i)) (F + (digs inp i).length) (genFrac inp fuel i sig fe cnt).2.1
        (genFrac inp fuel i sig fe cnt).2.2.1 (genFrac inp fuel i sig fe cnt).2.2.2
  | 0, i, sig, fe, cnt, V, F, h, hI => by
    rw [digs_nil inp (by omega)]; exact ⟨rfl, hI⟩
  | fuel + 1, i, sig, fe, cnt, V, F, h, hI => by
    by_cases hc : i < inp.bytes.size ∧ isDigit (byte inp i) = true
    · have hd := digit_le hc.2
      have hdv : digitVal (byte inp i) = (byte inp i).toNat - 0x30 := rfl
      have hd9 : digitVal (byte inp i) ≤ 9 := by omega
      rw [genFrac_step inp fuel i sig fe cnt hc, digs_cons inp hc.1 hc.2, dv_cons, ← hdv]
      have := genFrac_inv inp fuel (i + 1) _ _ _ (10 * V + digitVal (byte inp i)) (F + 1)
        (by omega) (fracStep_inv V F sig fe cnt _ hd9 hI)
      simp only [List.length_cons]
      rw [show i + ((digs inp (i + 1)).length + 1) = i + 1 + (digs inp (i + 1)).length by omega,
        show F + ((digs inp (i + 1)).length + 1) = F + 1 + (digs inp (i + 1)).length by omega]
      exact this
    · rw [digs_nil inp hc]
      have : (decide (i < inp.bytes.size) && isDigit (byte inp i)) = false := by
        by_cases hi : i < inp.bytes.size
        · simpa [hi] using hc
        · simp [hi]
      simp only [genFrac, this]
      exact ⟨rfl, hI⟩

/-! ## `expDigits` -/

/-- The clamped exponent: exact, or both at least `10^15`. -/
def ExpRel (a X : Nat) : Prop := a = X ∨ (10 ^ 15 ≤ a ∧ 10 ^ 15 ≤ X)

theorem expDigits_rel (inp : Input) : ∀ (fuel i a X : Nat), inp.bytes.size - i ≤ fuel →
    ExpRel a X →
    (expDigits inp fuel i a).1 = i + (digs inp i).length ∧
      ExpRel (expDigits inp fuel i a).2 (dv X (digs inp i))
  | 0, i, a, X, h, hr => by
    rw [digs_nil inp (by omega)]; exact ⟨rfl, hr⟩
  | fuel + 1, i, a, X, h, hr => by
    by_cases hc : i < inp.bytes.size ∧ isDigit (byte inp i) = true
    · have hd := digit_le hc.2
      have hdv : digitVal (byte inp i) = (byte inp i).toNat - 0x30 := rfl
      rw [digs_cons inp hc.1 hc.2, dv_cons, ← hdv]
      simp only [expDigits, hc.1, hc.2, decide_true, Bool.and_true, ite_true, List.length_cons]
      have := expDigits_rel inp fuel (i + 1)
        (if a < 10 ^ 15 then a * 10 + digitVal (byte inp i) else a)
        (10 * X + digitVal (byte inp i)) (by omega) (by
          rcases hr with rfl | ⟨h1, h2⟩
          · by_cases ha : a < 10 ^ 15
            · left; simp [ha, Nat.mul_comm]
            · right; simp only [ha, ite_false]; omega
          · right; have : ¬ a < 10 ^ 15 := by omega
            simp only [this, ite_false]; omega)
      rw [show i + ((digs inp (i + 1)).length + 1) = i + 1 + (digs inp (i + 1)).length by omega]
      exact this
    · rw [digs_nil inp hc]
      have : (decide (i < inp.bytes.size) && isDigit (byte inp i)) = false := by
        by_cases hi : i < inp.bytes.size
        · simpa [hi] using hc
        · simp [hi]
      simp only [expDigits, this]
      exact ⟨rfl, hr⟩

end SimdJson.Proofs.Number
