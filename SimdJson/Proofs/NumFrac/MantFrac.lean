import SimdJson.Proofs.NumMant.MantPure

/-!
# Number mantissa, fraction paths: the exits in terms of `fastMant`

From label `4:` (a point after `1 ≤ il < 16` digits, no bad leading zero) `fastMant` is its
fraction branch.
-/

namespace SimdJson.Stage2.NumFrac

open SimdJson.Spec SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal fastMant Mant)

/-- The fraction branch of `fastMant`. -/
theorem mantF_eq (rd : Nat → UInt8) (p : Nat) (h1 : 1 ≤ digitRun rd (digStart rd p) 16)
    (hlt : digitRun rd (digStart rd p) 16 < 16)
    (hz : rd (digStart rd p) = 0x30 → digitRun rd (digStart rd p) 16 = 1)
    (hd : rd (digStart rd p + digitRun rd (digStart rd p) 16) = 0x2e) :
    fastMant rd p =
      let D := digStart rd p
      let il := digitRun rd D 16
      let fl := digitRun rd (D + il + 1) (15 - il)
      if fl == 15 - il then
        let il2 := digitRun rd (D + 16) 16
        if il2 == 16 then .generic
        else if (if rd D == 0x30 then 21 else 20) < 16 + il2 then .generic
        else
          let f := 16 + il2 - il - 1
          if f == 0 then .fail
          else .frac true (decVal rd D il * 10 ^ f + decVal rd (D + il + 1) f) f (D + 16 + il2)
      else if fl == 0 then .fail
      else .frac false (decVal rd D il * 10 ^ fl + decVal rd (D + il + 1) fl) fl (D + il + 1 + fl) := by
  unfold fastMant
  simp only [fastMant_fold]
  have e16 : (digitRun rd (digStart rd p) 16 == 16) = false := by simp; omega
  have e0 : (digitRun rd (digStart rd p) 16 == 0) = false := by simp; omega
  have ez : (rd (digStart rd p) == 0x30 && decide (1 < digitRun rd (digStart rd p) 16)) = false := by
    by_cases h : rd (digStart rd p) = 0x30
    · have := hz h; simp [this]
    · simp [h]
  have ed : (rd (digStart rd p + digitRun rd (digStart rd p) 16) != 0x2e) = false := by simp [hd]
  simp only [e16, e0, ed, Bool.false_eq_true, ite_false]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have := hz h.1
    have h2 := of_decide_eq_true h.2
    omega
  · rfl

theorem mantS_fail (rd : Nat → UInt8) (p : Nat) (h1 : 1 ≤ digitRun rd (digStart rd p) 16)
    (hlt : digitRun rd (digStart rd p) 16 < 16)
    (hz : rd (digStart rd p) = 0x30 → digitRun rd (digStart rd p) 16 = 1)
    (hd : rd (digStart rd p + digitRun rd (digStart rd p) 16) = 0x2e)
    (hne : digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
      (15 - digitRun rd (digStart rd p) 16) < 15 - digitRun rd (digStart rd p) 16)
    (h0 : digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
      (15 - digitRun rd (digStart rd p) 16) = 0) :
    fastMant rd p = .fail := by
  rw [mantF_eq rd p h1 hlt hz hd]
  simp only
  rw [h0]
  have : (0 == 15 - digitRun rd (digStart rd p) 16) = false := by simp; omega
  simp [this]

theorem mantS_frac (rd : Nat → UInt8) (p : Nat) (h1 : 1 ≤ digitRun rd (digStart rd p) 16)
    (hlt : digitRun rd (digStart rd p) 16 < 16)
    (hz : rd (digStart rd p) = 0x30 → digitRun rd (digStart rd p) 16 = 1)
    (hd : rd (digStart rd p + digitRun rd (digStart rd p) 16) = 0x2e)
    (hne : digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
      (15 - digitRun rd (digStart rd p) 16) < 15 - digitRun rd (digStart rd p) 16)
    (h0 : 1 ≤ digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
      (15 - digitRun rd (digStart rd p) 16)) :
    fastMant rd p = .frac false
      (decVal rd (digStart rd p) (digitRun rd (digStart rd p) 16) *
          10 ^ digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
            (15 - digitRun rd (digStart rd p) 16) +
        decVal rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
          (digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
            (15 - digitRun rd (digStart rd p) 16)))
      (digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
        (15 - digitRun rd (digStart rd p) 16))
      (digStart rd p + digitRun rd (digStart rd p) 16 + 1 +
        digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
          (15 - digitRun rd (digStart rd p) 16)) := by
  rw [mantF_eq rd p h1 hlt hz hd]
  simp only
  have ea : (digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
      (15 - digitRun rd (digStart rd p) 16) == 15 - digitRun rd (digStart rd p) 16) = false := by
    simp; omega
  have eb : (digitRun rd (digStart rd p + digitRun rd (digStart rd p) 16 + 1)
      (15 - digitRun rd (digStart rd p) 16) == 0) = false := by simp; omega
  simp only [ea, eb, Bool.false_eq_true, ite_false]

end SimdJson.Stage2.NumFrac
