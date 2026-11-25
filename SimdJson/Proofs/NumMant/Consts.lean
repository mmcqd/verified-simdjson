import SimdJson.Proofs.NumMant.Lanes2

/-!
# Number mantissa: the NEON constants `v18 … v23` as literals
-/

namespace SimdJson.Stage2.NumMant

open SimdJson.Stage2 (tableVec)

theorem tableVec_v18 : tableVec 13136 = 0x0f0e0d0c0b0a09080706050403020100#128 := by decide
theorem tableVec_v19 : tableVec 13152 = 0x1211100f0e0d0c0b0a09080706050403#128 := by decide
theorem tableVec_v20 : tableVec 13168 = 0x0000000000000000ececec00ec01ec02#128 := by decide
theorem tableVec_v21 : tableVec 13184 = 0x010a010a010a010a010a010a010a010a#128 := by decide
theorem tableVec_v22 : tableVec 13200 = 0x00010064000100640001006400010064#128 := by decide
theorem tableVec_v23 : tableVec 13216 = 0x00000001000027100000000100002710#128 := by decide

end SimdJson.Stage2.NumMant
