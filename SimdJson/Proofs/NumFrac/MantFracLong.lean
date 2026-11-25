import SimdJson.Proofs.NumFrac.MantFrac

/-!
# Number mantissa, long fraction path: the exits in terms of `fastMant`
-/

namespace SimdJson.Stage2.NumFrac

open SimdJson.Spec SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal fastMant Mant)

/-- The long fraction branch of `fastMant`, with `D`, `il`, `il2` named. -/
theorem mantFL_eq (rd : Nat → UInt8) (p D il il2 : Nat) (hD : digStart rd p = D)
    (hil : digitRun rd D 16 = il) (hil2 : digitRun rd (D + 16) 16 = il2)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : rd D = 0x30 → il = 1) (hd : rd (D + il) = 0x2e)
    (hfull : digitRun rd (D + il + 1) (15 - il) = 15 - il) :
    fastMant rd p =
      if il2 == 16 then .generic
      else if (if rd D == 0x30 then 21 else 20) < 16 + il2 then .generic
      else if 16 + il2 - il - 1 == 0 then .fail
      else .frac true (decVal rd D il * 10 ^ (16 + il2 - il - 1) +
        decVal rd (D + il + 1) (16 + il2 - il - 1)) (16 + il2 - il - 1) (D + 16 + il2) := by
  subst hD hil hil2
  rw [mantF_eq rd p h1 hlt hz hd]
  simp only
  rw [hfull]
  simp

theorem mantFL_generic (rd : Nat → UInt8) (p D il il2 : Nat) (hD : digStart rd p = D)
    (hil : digitRun rd D 16 = il) (hil2 : digitRun rd (D + 16) 16 = il2)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : rd D = 0x30 → il = 1) (hd : rd (D + il) = 0x2e)
    (hfull : digitRun rd (D + il + 1) (15 - il) = 15 - il)
    (hg : il2 = 16 ∨ (if rd D = 0x30 then 21 else 20) < 16 + il2) :
    fastMant rd p = .generic := by
  rw [mantFL_eq rd p D il il2 hD hil hil2 h1 hlt hz hd hfull]
  rcases hg with h | h
  · simp [h]
  · by_cases h16 : il2 = 16
    · simp [h16]
    · by_cases h0 : rd D = 0x30
      · simp only [h0, ite_true] at h; simp [h16, h0, h]
      · simp only [h0, ite_false] at h; simp [h16, h0, h]

theorem mantFL_fail (rd : Nat → UInt8) (p D il il2 : Nat) (hD : digStart rd p = D)
    (hil : digitRun rd D 16 = il) (hil2 : digitRun rd (D + 16) 16 = il2)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : rd D = 0x30 → il = 1) (hd : rd (D + il) = 0x2e)
    (hfull : digitRun rd (D + il + 1) (15 - il) = 15 - il) (h16 : il2 ≠ 16)
    (hm : ¬ (if rd D = 0x30 then 21 else 20) < 16 + il2) (hf : 16 + il2 - il - 1 = 0) :
    fastMant rd p = .fail := by
  rw [mantFL_eq rd p D il il2 hD hil hil2 h1 hlt hz hd hfull]
  by_cases h0 : rd D = 0x30
  · simp only [h0, ite_true] at hm; simp [h16, h0, hm, hf]
  · simp only [h0, ite_false] at hm; simp [h16, h0, hm, hf]

theorem mantFL_frac (rd : Nat → UInt8) (p D il il2 : Nat) (hD : digStart rd p = D)
    (hil : digitRun rd D 16 = il) (hil2 : digitRun rd (D + 16) 16 = il2)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : rd D = 0x30 → il = 1) (hd : rd (D + il) = 0x2e)
    (hfull : digitRun rd (D + il + 1) (15 - il) = 15 - il) (h16 : il2 ≠ 16)
    (hm : ¬ (if rd D = 0x30 then 21 else 20) < 16 + il2) (hf : 16 + il2 - il - 1 ≠ 0) :
    fastMant rd p = .frac true (decVal rd D il * 10 ^ (16 + il2 - il - 1) +
        decVal rd (D + il + 1) (16 + il2 - il - 1)) (16 + il2 - il - 1) (D + 16 + il2) := by
  rw [mantFL_eq rd p D il il2 hD hil hil2 h1 hlt hz hd hfull]
  have e1 : (16 + il2 - il - 1 == 0) = false := by simpa using hf
  by_cases h0 : rd D = 0x30
  · simp only [h0, ite_true] at hm; simp [h16, h0, hm, e1]
  · simp only [h0, ite_false] at hm; simp [h16, h0, hm, e1]

end SimdJson.Stage2.NumFrac
