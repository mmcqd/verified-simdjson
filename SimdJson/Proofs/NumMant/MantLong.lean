import SimdJson.Proofs.NumMant.MantPure

/-!
# Number mantissa: the exits of the long integer path in terms of `fastMant`
-/

namespace SimdJson.Stage2.NumMant

open SimdJson.Spec
open SimdJson.Model.Stage2 (digitRun decVal fastMant Mant)

theorem mantL_fail (rd : Nat → UInt8) (p : Nat) (h16 : digitRun rd (digStart rd p) 16 = 16)
    (h0 : rd (digStart rd p) = 0x30) : fastMant rd p = .fail := by
  unfold fastMant
  simp only [fastMant_fold]
  simp [h16, h0]

theorem mantL_generic (rd : Nat → UInt8) (p : Nat) (h16 : digitRun rd (digStart rd p) 16 = 16)
    (h0 : rd (digStart rd p) ≠ 0x30)
    (hg : digitRun rd (digStart rd p + 16) 16 = 16 ∨
      rd (digStart rd p + 16 + digitRun rd (digStart rd p + 16) 16) = 0x2e ∨
      2 < digitRun rd (digStart rd p + 16) 16) : fastMant rd p = .generic := by
  unfold fastMant
  simp only [fastMant_fold]
  have e1 : (rd (digStart rd p) == 0x30) = false := by simpa using h0
  simp only [h16, beq_self_eq_true, ite_true, e1, Bool.false_eq_true, ite_false]
  rcases hg with h | h | h
  · simp [h]
  · by_cases h' : digitRun rd (digStart rd p + 16) 16 = 16
    · simp [h']
    · have e2 : (digitRun rd (digStart rd p + 16) 16 == 16) = false := by simpa using h'
      simp [e2, h]
  · by_cases h' : digitRun rd (digStart rd p + 16) 16 = 16
    · simp [h']
    · have e2 : (digitRun rd (digStart rd p + 16) 16 == 16) = false := by simpa using h'
      simp only [e2, Bool.false_eq_true, ite_false]
      simp [h]

theorem mantL_int (rd : Nat → UInt8) (p : Nat) (h16 : digitRun rd (digStart rd p) 16 = 16)
    (h0 : rd (digStart rd p) ≠ 0x30) (h2 : digitRun rd (digStart rd p + 16) 16 ≤ 2)
    (hd : rd (digStart rd p + 16 + digitRun rd (digStart rd p + 16) 16) ≠ 0x2e) :
    fastMant rd p = .int (decVal rd (digStart rd p) (16 + digitRun rd (digStart rd p + 16) 16))
      (digStart rd p + 16 + digitRun rd (digStart rd p + 16) 16) := by
  unfold fastMant
  simp only [fastMant_fold]
  have e1 : (rd (digStart rd p) == 0x30) = false := by simpa using h0
  have e2 : (digitRun rd (digStart rd p + 16) 16 == 16) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; omega
  have e3 : (rd (digStart rd p + 16 + digitRun rd (digStart rd p + 16) 16) == 0x2e) = false := by
    simpa using hd
  have e4 : ¬ 2 < digitRun rd (digStart rd p + 16) 16 := by omega
  simp only [h16, beq_self_eq_true, ite_true, e1, e2, e3, e4, Bool.false_eq_true, ite_false]

end SimdJson.Stage2.NumMant
