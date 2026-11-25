import SimdJson.Proofs.NumMant.EntryA

/-!
# Number mantissa: the exits of the entry code in terms of `fastMant`
-/

namespace SimdJson.Stage2.NumMant

open SimdJson.Spec
open SimdJson.Model.Stage2 (digitRun decVal fastMant Mant)

theorem fastMant_fold (rd : Nat → UInt8) (p : Nat) :
    (if rd p == 0x2d then p + 1 else p) = digStart rd p := rfl

theorem mant_fail (rd : Nat → UInt8) (p : Nat) (hlt : digitRun rd (digStart rd p) 16 < 16)
    (h : digitRun rd (digStart rd p) 16 = 0 ∨
      (rd (digStart rd p) = 0x30 ∧ 1 < digitRun rd (digStart rd p) 16)) :
    fastMant rd p = .fail := by
  unfold fastMant
  simp only [fastMant_fold]
  have e16 : (digitRun rd (digStart rd p) 16 == 16) = false := by simp; omega
  simp only [e16, Bool.false_eq_true, ite_false]
  rcases h with h | ⟨h0, h1⟩
  · simp [h]
  · have e0 : (digitRun rd (digStart rd p) 16 == 0) = false := by simp; omega
    simp [e0, h0, h1]

theorem mant_int (rd : Nat → UInt8) (p : Nat) (h1 : 1 ≤ digitRun rd (digStart rd p) 16)
    (hlt : digitRun rd (digStart rd p) 16 < 16)
    (hz : rd (digStart rd p) = 0x30 → digitRun rd (digStart rd p) 16 = 1)
    (hd : rd (digStart rd p + digitRun rd (digStart rd p) 16) ≠ 0x2e) :
    fastMant rd p = .int (decVal rd (digStart rd p) (digitRun rd (digStart rd p) 16))
      (digStart rd p + digitRun rd (digStart rd p) 16) := by
  unfold fastMant
  simp only [fastMant_fold]
  have e16 : (digitRun rd (digStart rd p) 16 == 16) = false := by simp; omega
  have e0 : (digitRun rd (digStart rd p) 16 == 0) = false := by simp; omega
  have ez : (rd (digStart rd p) == 0x30 && decide (1 < digitRun rd (digStart rd p) 16)) = false := by
    by_cases h : rd (digStart rd p) = 0x30
    · have := hz h; simp [this]
    · simp [h]
  have ed : (rd (digStart rd p + digitRun rd (digStart rd p) 16) != 0x2e) = true := by simpa using hd
  simp only [e16, e0, ez, ed, Bool.false_eq_true, ite_false, ite_true]
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have h2 := of_decide_eq_true h.2
    have := hz h.1
    omega
  · rfl

end SimdJson.Stage2.NumMant
