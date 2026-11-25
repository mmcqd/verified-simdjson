import SimdJson.Proofs.ObjNum.Fin

/-! # Numbers in objects: the three `OBJ_COMMA_KEY` sites of `.Lo_num` -/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false


set_option maxHeartbeats 1000000 in
/-- `OBJ_COMMA_KEY` after an integer (`50:`, stub `.Lks2`) (at `0xdf0`). -/
theorem on_comma_int (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call)
    (entry : State) (σ₁ : S) (d : Data) (hwf : c.WellFormed) :
    OlCommaKey base c entry σ₁ d 0xdf0#64 := by
  intro s r hpc hinv hc hres hcont
  have hc0 := stage2_fetch base onum_decode_0xdf0
  have hc1 := stage2_fetch base onum_decode_0xdf4
  have hc2 := stage2_fetch base onum_decode_0xdf8
  have hc3 := stage2_fetch base onum_decode_0xdfc
  have hc4 := stage2_fetch base onum_decode_0xe00
  have hc5 := stage2_fetch base onum_decode_0xe04
  have hf0 := stage2_fetch base onum_decode_0xe08
  have hf1 := stage2_fetch base onum_decode_0xe0c
  have hf2 := stage2_fetch base onum_decode_0xe10
  have hf3 := stage2_fetch base onum_decode_0xe14
  have hf4 := stage2_fetch base onum_decode_0xe18
  have hf5 := stage2_fetch base onum_decode_0xe1c
  have hf6 := stage2_fetch base onum_decode_0xe20
  have hg0 := stage2_fetch base onum_decode_0xe24
  have hg1 := stage2_fetch base onum_decode_0xe28
  have hg2 := stage2_fetch base onum_decode_0xe2c
  have hg3 := stage2_fetch base onum_decode_0xe30
  have hg4 := stage2_fetch base onum_decode_0xe34
  have hg5 := stage2_fetch base onum_decode_0xe38
  have hg6 := stage2_fetch base onum_decode_0xe3c
  have hg7 := stage2_fetch base onum_decode_0xe40
  have hg8 := stage2_fetch base onum_decode_0xe44
  have hg9 := stage2_fetch base onum_decode_0xe48
  have hg10 := stage2_fetch base onum_decode_0xe4c
  have hg11 := stage2_fetch base onum_decode_0xe50
  have hg12 := stage2_fetch base onum_decode_0xe54
  have hg13 := stage2_fetch base onum_decode_0xe58
  have hg14 := stage2_fetch base onum_decode_0xe5c
  have hg15 := stage2_fetch base onum_decode_0xe60
  have ht0 := stage2_fetch base onum_decode_0xe64
  have ht1 := stage2_fetch base onum_decode_0xe68
  have ht2 := stage2_fetch base onum_decode_0xe6c
  have ht3 := stage2_fetch base onum_decode_0xe70
  have ht4 := stage2_fetch base onum_decode_0xe74
  have ht5 := stage2_fetch base onum_decode_0xe78
  have ht6 := stage2_fetch base onum_decode_0xe7c
  have ht7 := stage2_fetch base onum_decode_0xe80
  have ht8 := stage2_fetch base onum_decode_0xe84
  have ht9 := stage2_fetch base onum_decode_0xe88
  have ht10 := stage2_fetch base onum_decode_0xe8c
  have hs0 := stage2_fetch base onum_decode_0x14ec
  have hs1 := stage2_fetch base onum_decode_0x14f0
  exact obj_comma_key_spec hSlow base c entry σ₁ d s r 0xdf0#64 0xe08#64 0x14ec#64 0xe64#64
    _ _ _ _ _ _ _ hwf hpc hc0 hc1 hc2 hc3 hc4 hc5 (by bv_omega) (by decide)
    hf0 hf1 hf2 hf3 hf4 hf5 hf6 (by bv_omega) (by bv_omega) hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
    hg10 hg11 hg12 hg13 hg14 hg15 (by decide) ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10
    (by bv_omega) (by bv_omega) hs0 (by rw [BitVec.add_assoc]; exact hs1) (by bv_omega)
    (by bv_omega) hinv hc hres hcont

set_option maxHeartbeats 1000000 in
/-- `OBJ_COMMA_KEY` after a short fraction (stub `.Lks4`) (at `0xf5c`). -/
theorem on_comma_short (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call)
    (entry : State) (σ₁ : S) (d : Data) (hwf : c.WellFormed) :
    OlCommaKey base c entry σ₁ d 0xf5c#64 := by
  intro s r hpc hinv hc hres hcont
  have hc0 := stage2_fetch base onum_decode_0xf5c
  have hc1 := stage2_fetch base onum_decode_0xf60
  have hc2 := stage2_fetch base onum_decode_0xf64
  have hc3 := stage2_fetch base onum_decode_0xf68
  have hc4 := stage2_fetch base onum_decode_0xf6c
  have hc5 := stage2_fetch base onum_decode_0xf70
  have hf0 := stage2_fetch base onum_decode_0xf74
  have hf1 := stage2_fetch base onum_decode_0xf78
  have hf2 := stage2_fetch base onum_decode_0xf7c
  have hf3 := stage2_fetch base onum_decode_0xf80
  have hf4 := stage2_fetch base onum_decode_0xf84
  have hf5 := stage2_fetch base onum_decode_0xf88
  have hf6 := stage2_fetch base onum_decode_0xf8c
  have hg0 := stage2_fetch base onum_decode_0xf90
  have hg1 := stage2_fetch base onum_decode_0xf94
  have hg2 := stage2_fetch base onum_decode_0xf98
  have hg3 := stage2_fetch base onum_decode_0xf9c
  have hg4 := stage2_fetch base onum_decode_0xfa0
  have hg5 := stage2_fetch base onum_decode_0xfa4
  have hg6 := stage2_fetch base onum_decode_0xfa8
  have hg7 := stage2_fetch base onum_decode_0xfac
  have hg8 := stage2_fetch base onum_decode_0xfb0
  have hg9 := stage2_fetch base onum_decode_0xfb4
  have hg10 := stage2_fetch base onum_decode_0xfb8
  have hg11 := stage2_fetch base onum_decode_0xfbc
  have hg12 := stage2_fetch base onum_decode_0xfc0
  have hg13 := stage2_fetch base onum_decode_0xfc4
  have hg14 := stage2_fetch base onum_decode_0xfc8
  have hg15 := stage2_fetch base onum_decode_0xfcc
  have ht0 := stage2_fetch base onum_decode_0xfd0
  have ht1 := stage2_fetch base onum_decode_0xfd4
  have ht2 := stage2_fetch base onum_decode_0xfd8
  have ht3 := stage2_fetch base onum_decode_0xfdc
  have ht4 := stage2_fetch base onum_decode_0xfe0
  have ht5 := stage2_fetch base onum_decode_0xfe4
  have ht6 := stage2_fetch base onum_decode_0xfe8
  have ht7 := stage2_fetch base onum_decode_0xfec
  have ht8 := stage2_fetch base onum_decode_0xff0
  have ht9 := stage2_fetch base onum_decode_0xff4
  have ht10 := stage2_fetch base onum_decode_0xff8
  have hs0 := stage2_fetch base onum_decode_0x14fc
  have hs1 := stage2_fetch base onum_decode_0x1500
  exact obj_comma_key_spec hSlow base c entry σ₁ d s r 0xf5c#64 0xf74#64 0x14fc#64 0xfd0#64
    _ _ _ _ _ _ _ hwf hpc hc0 hc1 hc2 hc3 hc4 hc5 (by bv_omega) (by decide)
    hf0 hf1 hf2 hf3 hf4 hf5 hf6 (by bv_omega) (by bv_omega) hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
    hg10 hg11 hg12 hg13 hg14 hg15 (by decide) ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10
    (by bv_omega) (by bv_omega) hs0 (by rw [BitVec.add_assoc]; exact hs1) (by bv_omega)
    (by bv_omega) hinv hc hres hcont

set_option maxHeartbeats 1000000 in
/-- `OBJ_COMMA_KEY` at `27:` after an inline conversion (stub `.Lks3`) (at `0x1188`). -/
theorem on_comma_27 (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call)
    (entry : State) (σ₁ : S) (d : Data) (hwf : c.WellFormed) :
    OlCommaKey base c entry σ₁ d 0x1188#64 := by
  intro s r hpc hinv hc hres hcont
  have hc0 := stage2_fetch base onum_decode_0x1188
  have hc1 := stage2_fetch base onum_decode_0x118c
  have hc2 := stage2_fetch base onum_decode_0x1190
  have hc3 := stage2_fetch base onum_decode_0x1194
  have hc4 := stage2_fetch base onum_decode_0x1198
  have hc5 := stage2_fetch base onum_decode_0x119c
  have hf0 := stage2_fetch base onum_decode_0x11a0
  have hf1 := stage2_fetch base onum_decode_0x11a4
  have hf2 := stage2_fetch base onum_decode_0x11a8
  have hf3 := stage2_fetch base onum_decode_0x11ac
  have hf4 := stage2_fetch base onum_decode_0x11b0
  have hf5 := stage2_fetch base onum_decode_0x11b4
  have hf6 := stage2_fetch base onum_decode_0x11b8
  have hg0 := stage2_fetch base onum_decode_0x11bc
  have hg1 := stage2_fetch base onum_decode_0x11c0
  have hg2 := stage2_fetch base onum_decode_0x11c4
  have hg3 := stage2_fetch base onum_decode_0x11c8
  have hg4 := stage2_fetch base onum_decode_0x11cc
  have hg5 := stage2_fetch base onum_decode_0x11d0
  have hg6 := stage2_fetch base onum_decode_0x11d4
  have hg7 := stage2_fetch base onum_decode_0x11d8
  have hg8 := stage2_fetch base onum_decode_0x11dc
  have hg9 := stage2_fetch base onum_decode_0x11e0
  have hg10 := stage2_fetch base onum_decode_0x11e4
  have hg11 := stage2_fetch base onum_decode_0x11e8
  have hg12 := stage2_fetch base onum_decode_0x11ec
  have hg13 := stage2_fetch base onum_decode_0x11f0
  have hg14 := stage2_fetch base onum_decode_0x11f4
  have hg15 := stage2_fetch base onum_decode_0x11f8
  have ht0 := stage2_fetch base onum_decode_0x11fc
  have ht1 := stage2_fetch base onum_decode_0x1200
  have ht2 := stage2_fetch base onum_decode_0x1204
  have ht3 := stage2_fetch base onum_decode_0x1208
  have ht4 := stage2_fetch base onum_decode_0x120c
  have ht5 := stage2_fetch base onum_decode_0x1210
  have ht6 := stage2_fetch base onum_decode_0x1214
  have ht7 := stage2_fetch base onum_decode_0x1218
  have ht8 := stage2_fetch base onum_decode_0x121c
  have ht9 := stage2_fetch base onum_decode_0x1220
  have ht10 := stage2_fetch base onum_decode_0x1224
  have hs0 := stage2_fetch base onum_decode_0x14f4
  have hs1 := stage2_fetch base onum_decode_0x14f8
  exact obj_comma_key_spec hSlow base c entry σ₁ d s r 0x1188#64 0x11a0#64 0x14f4#64 0x11fc#64
    _ _ _ _ _ _ _ hwf hpc hc0 hc1 hc2 hc3 hc4 hc5 (by bv_omega) (by decide)
    hf0 hf1 hf2 hf3 hf4 hf5 hf6 (by bv_omega) (by bv_omega) hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9
    hg10 hg11 hg12 hg13 hg14 hg15 (by decide) ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10
    (by bv_omega) (by bv_omega) hs0 (by rw [BitVec.add_assoc]; exact hs1) (by bv_omega)
    (by bv_omega) hinv hc hres hcont

end SimdJson.Stage2
