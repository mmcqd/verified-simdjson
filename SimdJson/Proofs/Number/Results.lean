import SimdJson.Proofs.Number.Generic

/-!
# From significand and exponent to the `DomNumber`

The generic parser's conversions (`int` and `float` branches of `genericNumber`) against
`toDomNumber`, given the arithmetic statements.
-/

namespace SimdJson.Proofs.Number

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

theorem elGeneral_zero (sig : Nat) (q : Int) (h : q < -342) : elGeneral sig q = .zero := by
  unfold elGeneral; simp [h]

theorem elGeneral_inf (sig : Nat) (q : Int) (h1 : ¬ q < -342) (h : 308 < q) :
    elGeneral sig q = .infinite := by
  unfold elGeneral; simp [h1, h]

theorem nearest_small (hGeneral : ElGeneralCorrectStatement) (sig : Nat) (q : Int)
    (h0 : 0 < sig) (h1 : sig < 2 ^ 64) (h : q < -342) : nearestBits sig q = some 0 := by
  have := hGeneral sig q h0 h1
  rw [elGeneral_zero sig q h] at this
  exact this

theorem nearest_large (hGeneral : ElGeneralCorrectStatement) (sig : Nat) (q : Int)
    (h0 : 0 < sig) (h1 : sig < 2 ^ 64) (h : 308 < q) : nearestBits sig q = none := by
  have := hGeneral sig q h0 h1
  rw [elGeneral_inf sig q (by omega) h] at this
  exact this

/-- `elSlow` is the correctly rounded double, given the routine and the fallback. -/
theorem elSlow_eq (hGeneral : ElGeneralCorrectStatement) (inp : Input) (p : Nat) (neg : Bool)
    (sig : Nat) (e : Int) (h0 : 0 < sig) (h1 : sig < 2 ^ 64) (res : Option UInt64)
    (hres : res = (nearestBits sig e).map (fun b => UInt64.ofNat (signBit neg + b)))
    (hfb : exactFallback inp p = res) :
    elSlow inp p neg sig e = res := by
  unfold elSlow
  have hs : (sig == 0) = false := by simp; omega
  simp only [hs, Bool.false_eq_true, ite_false]
  have hG := hGeneral sig e h0 h1
  cases hEL : elGeneral sig e with
  | value bits => rw [hEL] at hG; simp only at hG; rw [hres, hG]; rfl
  | zero => rw [hEL] at hG; simp only at hG; rw [hres, hG]; simp
  | infinite => rw [hEL] at hG; simp only at hG; rw [hres, hG]; rfl
  | fallback => exact hfb

theorem int_branch (neg : Bool) (T : Nat) :
    (if decide (2 ^ 64 ≤ T) = true then none
     else if (!neg) = true then
       some (if T % 2 ^ 64 < 2 ^ 63 then DomNumber.int (T % 2 ^ 64) else .uint (T % 2 ^ 64))
     else if 2 ^ 63 < T % 2 ^ 64 then none
     else some (.int (-((T % 2 ^ 64 : Nat) : Int)))) =
    toDomNumber { negative := neg, mantissa := T, exponent := 0, integral := true } := by
  unfold toDomNumber
  by_cases hT : 2 ^ 64 ≤ T
  · simp only [hT, decide_true, ite_true]
    cases neg
    · simp only [Bool.false_eq_true, ite_false]
      rw [if_neg (by omega), if_neg (by omega)]
    · simp only [ite_true]; rw [if_neg (by omega)]
  · have hm : T % 2 ^ 64 = T := Nat.mod_eq_of_lt (by omega)
    simp only [hT, decide_false, Bool.false_eq_true, ite_false, hm]
    cases neg
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      by_cases h : T < 2 ^ 63
      · simp only [h, ite_true]; congr 2; omega
      · simp [h, show T < 2 ^ 64 by omega]
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
      by_cases h : 2 ^ 63 < T
      · simp [h, show ¬ T ≤ 2 ^ 63 by omega]
      · simp [h, show T ≤ 2 ^ 63 by omega]

theorem pow15 : (10 : Nat) ^ 15 = 1000000000000000 := by decide

theorem float_branch (hGeneral : ElGeneralCorrectStatement) (inp : Input) (p : Nat) (neg : Bool)
    (V F sig : Nat) (fe : Int) (cnt X a : Nat) (eneg : Bool)
    (hInv : FracInv V F sig fe cnt) (hfe : fe ≤ 0) (hF : F < 2 ^ 31) (ha : ExpRel a X)
    (hfb : exactFallback inp p = decimalToBinary64 neg V ((if eneg then -(X : Int) else X) - F)) :
    (if 19 < cnt then (exactFallback inp p).map DomNumber.double
     else if (sig == 0) = true then some (DomNumber.double (UInt64.ofNat (signBit neg)))
     else if (if eneg then fe - a else fe + a) < -342 then
       some (DomNumber.double (UInt64.ofNat (signBit neg)))
     else if 308 < (if eneg then fe - a else fe + a) then none
     else (elSlow inp p neg sig (if eneg then fe - a else fe + a)).map DomNumber.double) =
    (decimalToBinary64 neg V ((if eneg then -(X : Int) else X) - F)).map DomNumber.double := by
  by_cases hc : 19 < cnt
  · rw [if_pos hc, hfb]
  rw [if_neg hc]
  obtain ⟨hs, h0, z, hz, hV, _⟩ := hInv.2 (by omega)
  have hle : 10 ^ cnt ≤ 10 ^ 19 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsig64 : sig < 2 ^ 64 := by have := pow10_19_lt; omega
  by_cases hsig : sig = 0
  · subst hsig
    simp only [Nat.zero_mul] at hV
    rw [hV, dtb_eq_nearestBits]; simp
  have hsig' : (sig == 0) = false := by simpa using hsig
  rw [if_neg (by simp [hsig'])]
  have hpos : 0 < sig := by omega
  have hV0 : V ≠ 0 := by
    rw [hV]; exact Nat.ne_of_gt (Nat.mul_pos hpos (Nat.pow_pos (by decide)))
  -- the spec, through the significand
  have hspec : decimalToBinary64 neg V ((if eneg then -(X : Int) else X) - F) =
      (nearestBits sig (if eneg then fe - X else fe + X)).map
        (fun b => UInt64.ofNat (signBit neg + b)) := by
    rw [dtb_eq_nearestBits, if_neg hV0, hV, nearestBits_scale sig z _ hpos]
    congr 2
    cases eneg <;> simp <;> omega
  unfold ExpRel at ha; rw [pow15] at ha
  by_cases hlo : (if eneg then fe - a else fe + a) < -342
  · rw [if_pos hlo, hspec, nearest_small hGeneral sig _ hpos hsig64 (by
      rcases ha with rfl | ⟨h1, h2⟩
      · exact hlo
      · cases eneg <;> simp at hlo ⊢ <;> omega)]
    simp
  rw [if_neg hlo]
  by_cases hhi : 308 < (if eneg then fe - a else fe + a)
  · rw [if_pos hhi, hspec, nearest_large hGeneral sig _ hpos hsig64 (by
      rcases ha with rfl | ⟨h1, h2⟩
      · exact hhi
      · cases eneg <;> simp at hhi ⊢ <;> omega)]
    rfl
  rw [if_neg hhi]
  have haX : a = X := by
    rcases ha with h | ⟨h1, h2⟩
    · exact h
    · exfalso; cases eneg <;> simp at hlo hhi <;> omega
  subst haX
  rw [elSlow_eq hGeneral inp p neg sig _ hpos hsig64 _ rfl (by rw [hfb, hspec]), hspec]

end SimdJson.Proofs.Number
