import SimdJson.Proofs.ObjKey.Spec
import SimdJson.Proofs.ObjCont.Gen

/-!
# Stage 2 objects: the `OBJ_KEY` of each `OBJ_CONT` expansion

`oc_KeyAt` at the two `OBJ_CONT` sites, from `obj_key_spec`: `.Lobject_continue` (`0x17b0`,
`KEY_STUB 11`) and the inline copy after `.Lo_str`'s `STRING` (`0xc90`, `KEY_STUB 1`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 1000000 in
/-- The `OBJ_KEY` of the `OBJ_CONT` at `0x17b0` (`STRING` at `0x17d4`, `KEY_STUB` at `0x185c`, `back` at
    `0x1830`). -/
theorem oc_key_at_cont (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call) (entry : State)
    (hwf : c.WellFormed) : oc_KeyAt base c entry 0x17b0#64 := by
  intro σ d s r p hpc hrun hinv hp hq hx9 hroom hres hcont
  have hf0 := stage2_fetch base oc_decode_0x17d4
  have hf1 := stage2_fetch base oc_decode_0x17d8
  have hf2 := stage2_fetch base oc_decode_0x17dc
  have hf3 := stage2_fetch base oc_decode_0x17e0
  have hf4 := stage2_fetch base oc_decode_0x17e4
  have hf5 := stage2_fetch base oc_decode_0x17e8
  have hf6 := stage2_fetch base oc_decode_0x17ec
  have hg0 := stage2_fetch base oc_decode_0x17f0
  have hg1 := stage2_fetch base oc_decode_0x17f4
  have hg2 := stage2_fetch base oc_decode_0x17f8
  have hg3 := stage2_fetch base oc_decode_0x17fc
  have hg4 := stage2_fetch base oc_decode_0x1800
  have hg5 := stage2_fetch base oc_decode_0x1804
  have hg6 := stage2_fetch base oc_decode_0x1808
  have hg7 := stage2_fetch base oc_decode_0x180c
  have hg8 := stage2_fetch base oc_decode_0x1810
  have hg9 := stage2_fetch base oc_decode_0x1814
  have hg10 := stage2_fetch base oc_decode_0x1818
  have hg11 := stage2_fetch base oc_decode_0x181c
  have hg12 := stage2_fetch base oc_decode_0x1820
  have hg13 := stage2_fetch base oc_decode_0x1824
  have hg14 := stage2_fetch base oc_decode_0x1828
  have hg15 := stage2_fetch base oc_decode_0x182c
  have ht0 := stage2_fetch base oc_decode_0x1830
  have ht1 := stage2_fetch base oc_decode_0x1834
  have ht2 := stage2_fetch base oc_decode_0x1838
  have ht3 := stage2_fetch base oc_decode_0x183c
  have ht4 := stage2_fetch base oc_decode_0x1840
  have ht5 := stage2_fetch base oc_decode_0x1844
  have ht6 := stage2_fetch base oc_decode_0x1848
  have ht7 := stage2_fetch base oc_decode_0x184c
  have ht8 := stage2_fetch base oc_decode_0x1850
  have ht9 := stage2_fetch base oc_decode_0x1854
  have ht10 := stage2_fetch base oc_decode_0x1858
  have hs0 := stage2_fetch base oc_decode_0x185c
  have hs1 := stage2_fetch base oc_decode_0x1860
  exact obj_key_spec hSlow base c entry σ d s r p 0x17d4#64 0x185c#64 0x1830#64
    128#64 112#64 408#64 (-3096#64) 384#64 (-48#64) hwf (by simp [hpc]) hrun hf0 hf1 hf2 hf3
    hf4 hf5 hf6 (by bv_omega) (by bv_omega) hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg12
    hg13 hg14 hg15 (by decide) ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 (by bv_omega)
    (by bv_omega) hs0 (by rw [BitVec.add_assoc]; exact hs1) (by bv_omega) (by bv_omega) hinv hp hq
    hx9 hroom hres hcont

set_option maxHeartbeats 1000000 in
/-- The `OBJ_KEY` of the `OBJ_CONT` at `0xc90` (`STRING` at `0xcb4`, `KEY_STUB` at `0xd3c`, `back` at
    `0xd10`). -/
theorem oc_key_at_str (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call) (entry : State)
    (hwf : c.WellFormed) : oc_KeyAt base c entry 0xc90#64 := by
  intro σ d s r p hpc hrun hinv hp hq hx9 hroom hres hcont
  have hf0 := stage2_fetch base oc_decode_0xcb4
  have hf1 := stage2_fetch base oc_decode_0xcb8
  have hf2 := stage2_fetch base oc_decode_0xcbc
  have hf3 := stage2_fetch base oc_decode_0xcc0
  have hf4 := stage2_fetch base oc_decode_0xcc4
  have hf5 := stage2_fetch base oc_decode_0xcc8
  have hf6 := stage2_fetch base oc_decode_0xccc
  have hg0 := stage2_fetch base oc_decode_0xcd0
  have hg1 := stage2_fetch base oc_decode_0xcd4
  have hg2 := stage2_fetch base oc_decode_0xcd8
  have hg3 := stage2_fetch base oc_decode_0xcdc
  have hg4 := stage2_fetch base oc_decode_0xce0
  have hg5 := stage2_fetch base oc_decode_0xce4
  have hg6 := stage2_fetch base oc_decode_0xce8
  have hg7 := stage2_fetch base oc_decode_0xcec
  have hg8 := stage2_fetch base oc_decode_0xcf0
  have hg9 := stage2_fetch base oc_decode_0xcf4
  have hg10 := stage2_fetch base oc_decode_0xcf8
  have hg11 := stage2_fetch base oc_decode_0xcfc
  have hg12 := stage2_fetch base oc_decode_0xd00
  have hg13 := stage2_fetch base oc_decode_0xd04
  have hg14 := stage2_fetch base oc_decode_0xd08
  have hg15 := stage2_fetch base oc_decode_0xd0c
  have ht0 := stage2_fetch base oc_decode_0xd10
  have ht1 := stage2_fetch base oc_decode_0xd14
  have ht2 := stage2_fetch base oc_decode_0xd18
  have ht3 := stage2_fetch base oc_decode_0xd1c
  have ht4 := stage2_fetch base oc_decode_0xd20
  have ht5 := stage2_fetch base oc_decode_0xd24
  have ht6 := stage2_fetch base oc_decode_0xd28
  have ht7 := stage2_fetch base oc_decode_0xd2c
  have ht8 := stage2_fetch base oc_decode_0xd30
  have ht9 := stage2_fetch base oc_decode_0xd34
  have ht10 := stage2_fetch base oc_decode_0xd38
  have hs0 := stage2_fetch base oc_decode_0xd3c
  have hs1 := stage2_fetch base oc_decode_0xd40
  exact obj_key_spec hSlow base c entry σ d s r p 0xcb4#64 0xd3c#64 0xd10#64
    128#64 112#64 3256#64 (-248#64) 3232#64 (-48#64) hwf (by simp [hpc]) hrun hf0 hf1 hf2 hf3
    hf4 hf5 hf6 (by bv_omega) (by bv_omega) hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg12
    hg13 hg14 hg15 (by decide) ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 (by bv_omega)
    (by bv_omega) hs0 (by rw [BitVec.add_assoc]; exact hs1) (by bv_omega) (by bv_omega) hinv hp hq
    hx9 hroom hres hcont

end SimdJson.Stage2
