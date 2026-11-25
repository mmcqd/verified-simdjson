import SimdJson.Proofs.Fallback.Bits
import SimdJson.Proofs.Fallback.Parse

/-!
# From the scanned digits to the double

What `exactFallback` does after its scan: the sticky digit, `fbTrim`, the two quick exits on the
decimal exponent `sci` of the leading digit, and `bigRound`. With the scan's invariant `Inv`
this gives the double nearest the number's value (`final_exact`), or, when the exponent was
clamped, the right verdict (`final_huge`, `final_tiny`).
-/

namespace SimdJson.Proofs.Fallback

open SimdJson.Spec SimdJson.Format SimdJson.Model.Stage2

/-! ## `fbTrim` -/

theorem fbTrim_spec : ∀ (fuel : Nat) (digs : List Nat) (fe : Int), digs ≠ [] →
    ∃ (d2 : List Nat) (h : Nat), fbTrim fuel digs fe = (d2, fe + h) ∧ d2 ≠ [] ∧
      val digs = val d2 * 10 ^ h ∧ d2.length + h = digs.length := by
  intro fuel
  induction fuel with
  | zero => intro digs fe hne; exact ⟨digs, 0, by simp [fbTrim], hne, by simp, by simp⟩
  | succ fuel ih =>
    intro digs fe hne
    unfold fbTrim
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨hlen, hlast⟩ := hc
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hlast
      have hys : ys ≠ [] := by
        intro h; subst h; simp at hlen
      have hd : (ys ++ [0]).dropLast = ys := by simp
      rw [hd]
      obtain ⟨d2, h, h1, h2, h3, h4⟩ := ih ys (fe + 1) hys
      refine ⟨d2, h + 1, ?_, h2, ?_, ?_⟩
      · rw [h1]; congr 1; push_cast; omega
      · rw [val_snoc, h3, Nat.pow_succ, Nat.add_zero, Nat.mul_assoc]
      · simp; omega
    · exact ⟨digs, 0, by simp, hne, by simp, by simp⟩

/-! ## After the scan -/

/-- `exactFallback` after the sticky digit. -/
def fbRound (sign : Nat) (digs : List Nat) (fe : Int) : Option UInt64 :=
  let (digs, fe) := fbTrim digs.length digs fe
  let sci : Int := fe + digs.length - 1
  if 309 < sci then none
  else if sci < -325 then some (UInt64.ofNat sign)
  else (bigRound (digs.foldl (fun acc d => acc * 10 + d) 0) fe).map
    (fun bits => UInt64.ofNat (sign + bits))

theorem exactFallback_eq {inp : Input} {p : Nat} {digs : List Nat} {trunc : Bool} {fe : Int}
    (h : fbParse inp p = (digs, trunc, fe)) :
    exactFallback inp p =
      if digs.isEmpty then some (UInt64.ofNat (signBit (byte inp p == 0x2d)))
      else if trunc then fbRound (signBit (byte inp p == 0x2d)) (digs ++ [1]) (fe - 1)
      else fbRound (signBit (byte inp p == 0x2d)) digs fe := by
  unfold exactFallback fbRound
  rw [h]
  cases trunc <;> rfl

theorem fbRound_eq (sign : Nat) (d1 : List Nat) (fe1 : Int) (hne : d1 ≠ []) (hpos : 0 < val d1) :
    fbRound sign d1 fe1 =
      if 309 < fe1 + d1.length - 1 then none
      else if fe1 + d1.length - 1 < -325 then some (UInt64.ofNat sign)
      else (dec (val d1) fe1).map (fun bits => UInt64.ofNat (sign + bits)) := by
  obtain ⟨d2, h, ht, hne2, hv, hl⟩ := fbTrim_spec d1.length d1 fe1 hne
  unfold fbRound
  rw [ht]
  simp only
  have hsci : fe1 + (h : Int) + (d2.length : Int) - 1 = fe1 + d1.length - 1 := by omega
  rw [hsci]
  have hp2 : 0 < val d2 := by
    rcases Nat.eq_zero_or_pos (val d2) with h0 | h0
    · rw [h0, Nat.zero_mul] at hv; omega
    · exact h0
  have hb : bigRound (d2.foldl (fun acc d => acc * 10 + d) 0) (fe1 + h) = dec (val d1) fe1 := by
    show bigRound (val d2) (fe1 + h) = _
    rw [bigRound_eq_dec _ _ hp2, hv, dec_scale _ _ _ hp2]
  rw [hb]

theorem length_pos {L : List Nat} (h : L ≠ []) : 1 ≤ L.length :=
  List.length_pos_iff.2 h

/-- The exact case: the exponent was read exactly, `fe = g + E`. -/
theorem final_exact (sign : Nat) (digs : List Nat) (trunc : Bool) (fe : Int) (w g r : Nat)
    (E : Int) (hne : digs ≠ []) (hv : w = val digs * 10 ^ g + r) (hr : r < 10 ^ g)
    (ht : trunc = decide (r ≠ 0)) (hfe : fe = g + E) (hl1 : digs.length ≤ 768)
    (hl2 : digs.length < 768 → g = 0) (hlo : 10 ^ (digs.length - 1) ≤ val digs)
    (hhi : val digs < 10 ^ digs.length) :
    (if trunc then fbRound sign (digs ++ [1]) (fe - 1) else fbRound sign digs fe) =
      (dec w E).map (fun bits => UInt64.ofNat (sign + bits)) := by
  have hlen := length_pos hne
  have hV : 0 < val digs := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hlo
  have hg0 : 0 < 10 ^ g := Nat.pow_pos (by decide)
  have hVg : val digs * 10 ^ g ≤ w := by omega
  have hw0 : 0 < w := Nat.lt_of_lt_of_le (Nat.mul_pos hV hg0) hVg
  have hwlt : w < 10 ^ (g + digs.length) := by
    have : (val digs + 1) * 10 ^ g ≤ 10 ^ digs.length * 10 ^ g := Nat.mul_le_mul_right _ hhi
    rw [Nat.succ_mul] at this
    rw [Nat.add_comm g, Nat.pow_add]
    omega
  cases trunc
  · have hr0 : r = 0 := by simpa using ht
    subst hr0
    simp only [Bool.false_eq_true, if_false]
    rw [fbRound_eq sign digs fe hne hV]
    by_cases c1 : 309 < fe + digs.length - 1
    · rw [if_pos c1, dec_huge (j := g + (digs.length - 1)) ?_ (by omega)]
      · rfl
      · calc 10 ^ (g + (digs.length - 1)) = 10 ^ (digs.length - 1) * 10 ^ g := by
              rw [Nat.pow_add, Nat.mul_comm]
          _ ≤ val digs * 10 ^ g := Nat.mul_le_mul_right _ hlo
          _ ≤ w := hVg
    · rw [if_neg c1]
      by_cases c2 : fe + digs.length - 1 < -325
      · rw [if_pos c2, dec_tiny (j := g + digs.length) hw0 hwlt (by omega)]
        simp
      · rw [if_neg c2, hv, Nat.add_zero, dec_scale _ _ _ hV, hfe, Int.add_comm]
  · have hr0 : r ≠ 0 := by simpa using ht
    have hg : 1 ≤ g := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      subst h0
      simp at hr; exact hr0 hr
    have hl : digs.length = 768 := by
      refine Nat.le_antisymm hl1 (Nat.not_lt.1 fun h => ?_)
      have := hl2 h; omega
    have hK : 10 ^ 767 ≤ val digs := by rw [hl] at hlo; simpa using hlo
    simp only [if_true]
    have hV' : 0 < val (digs ++ [1]) := by rw [val_snoc]; omega
    rw [fbRound_eq sign _ _ (by simp) hV']
    simp only [List.length_append, List.length_cons, List.length_nil, hl]
    by_cases c1 : 309 < fe - 1 + ((768 + (0 + 1) : Nat) : Int) - 1
    · rw [if_pos c1, dec_huge (j := g + 767) ?_ (by omega)]
      · rfl
      · calc 10 ^ (g + 767) = 10 ^ 767 * 10 ^ g := by rw [Nat.pow_add, Nat.mul_comm]
          _ ≤ val digs * 10 ^ g := Nat.mul_le_mul_right _ hK
          _ ≤ w := hVg
    · rw [if_neg c1]
      by_cases c2 : fe - 1 + ((768 + (0 + 1) : Nat) : Int) - 1 < -325
      · rw [if_pos c2, dec_tiny (j := g + 768) hw0 (by rw [← hl]; exact hwlt) (by omega)]
        simp
      · rw [if_neg c2]
        obtain ⟨P, hP⟩ : ∃ P, 10 ^ (g - 1) = P := ⟨_, rfl⟩
        have hP0 : 0 < P := hP ▸ Nat.pow_pos (by decide)
        have h10 : 10 ^ g = P * 10 := by
          rw [← hP, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hg]
        have hy : dec ((val digs * 10 + 1) * 10 ^ (g - 1)) E = dec (val digs * 10 + 1) (fe - 1) := by
          rw [dec_scale _ _ _ (by omega)]
          congr 1
          omega
        have e1 : val digs * (P * 10) = val digs * 10 * P := by
          rw [Nat.mul_comm P 10, Nat.mul_assoc]
        have e2 : (val digs * 10 + 1) * P = val digs * 10 * P + P := by
          rw [Nat.add_mul, Nat.one_mul]
        have e3 : (val digs + 1) * (P * 10) = val digs * (P * 10) + P * 10 := Nat.succ_mul _ _
        rw [h10] at hv hr
        have hb := dec_between (K := val digs) (g := g) (w := w)
          (y := (val digs * 10 + 1) * 10 ^ (g - 1)) (E := E) hK (by omega)
          (by rw [h10]; omega) (by rw [h10]; omega)
          (by rw [h10, hP]; omega) (by rw [h10, hP]; omega)
        rw [val_snoc, ← hy, ← hb]

/-- A clamped positive exponent: the value is at least `10^310`. -/
theorem final_huge (sign : Nat) (digs : List Nat) (trunc : Bool) (fe : Int) (hne : digs ≠ [])
    (hV : 0 < val digs) (htr : trunc = true → digs.length = 768)
    (hsci : 309 < fe + digs.length - 1) :
    (if trunc then fbRound sign (digs ++ [1]) (fe - 1) else fbRound sign digs fe) = none := by
  cases trunc
  · simp only [Bool.false_eq_true, if_false]
    rw [fbRound_eq sign digs fe hne hV, if_pos hsci]
  · have hl := htr rfl
    simp only [if_true]
    have hV' : 0 < val (digs ++ [1]) := by rw [val_snoc]; omega
    rw [fbRound_eq sign _ _ (by simp) hV', if_pos]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- A clamped negative exponent: the value is below `10^-325`. -/
theorem final_tiny (sign : Nat) (digs : List Nat) (trunc : Bool) (fe : Int) (hne : digs ≠ [])
    (hV : 0 < val digs) (htr : trunc = true → digs.length = 768)
    (hsci : fe + digs.length - 1 < -325) :
    (if trunc then fbRound sign (digs ++ [1]) (fe - 1) else fbRound sign digs fe) =
      some (UInt64.ofNat sign) := by
  cases trunc
  · simp only [Bool.false_eq_true, if_false]
    rw [fbRound_eq sign digs fe hne hV, if_neg (by omega), if_pos hsci]
  · have hl := htr rfl
    simp only [if_true]
    have hV' : 0 < val (digs ++ [1]) := by rw [val_snoc]; omega
    rw [fbRound_eq sign _ _ (by simp) hV', if_neg, if_pos]
    all_goals simp only [List.length_append, List.length_cons, List.length_nil]
    all_goals omega

/-- The specification's double for a non-zero mantissa. -/
theorem decimalToBinary64_pos (neg : Bool) (w : Nat) (E : Int) (hw : 0 < w) :
    decimalToBinary64 neg w E =
      (dec w E).map (fun bits => UInt64.ofNat ((if neg then 2 ^ 63 else 0) + bits)) := by
  unfold decimalToBinary64 dec
  have h0 : (w == 0) = false := by simp; omega
  simp only [h0, Bool.false_eq_true, if_false]

end SimdJson.Proofs.Fallback
