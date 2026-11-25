import SimdJson.Proofs.ObjKey.Spec

/-!
# Stage 2 objects: `.Lobject_first_field`

`mov x29, #1; OBJ_KEY .Lks0, .Lkb0; KEY_STUB 0`: the first member key of an object, entered
from the three `OBJECT_OPEN` expansions (and later from the prologue's root object). Stated
independently of any handler: the frame of `Inv` for the state with count `1` once `x29` is
set.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 1000000 in
/-- **`.Lobject_first_field`**, entered with `w9 = p` the first key's opening quote (the index
    entry before the cursor) and the frame of `Inv` for `{ σ with count := 1 }` except for
    `x29` (which the code sets): the function finishes with the model's result for
    `key … { σ with count := 1 } p`, provided every control point it reaches does. -/
theorem object_first_field_spec (hSlow : StringSlowStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat) (hwf : c.WellFormed)
    (hpc : s.pc = base + Stage2Labels.object_first_field) (hrun : s.status = .Running)
    (hinv : InvExceptPC base c entry .objCont { σ with count := 1 } d (s.writeReg64 .x29 1#64))
    (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p) (hq : byte (inputOf c.input) p = 0x22)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hroom : σ.str.size + 3 ≤ 3 * (p + 1))
    (hres : Result (inputOf c.input)
      (SimdJson.Model.Stage2.key (inputOf c.input) { σ with count := 1 } p) r)
    (hcont : Continues base c entry r
      (SimdJson.Model.Stage2.key (inputOf c.input) { σ with count := 1 } p)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hf0 := stage2_fetch base objkey_decode_0xba0
  have hf1 := stage2_fetch base objkey_decode_0xba4
  have hf2 := stage2_fetch base objkey_decode_0xba8
  have hf3 := stage2_fetch base objkey_decode_0xbac
  have hf4 := stage2_fetch base objkey_decode_0xbb0
  have hf5 := stage2_fetch base objkey_decode_0xbb4
  have hf6 := stage2_fetch base objkey_decode_0xbb8
  have hf7 := stage2_fetch base objkey_decode_0xbbc
  have hg0 := stage2_fetch base objkey_decode_0xbc0
  have hg1 := stage2_fetch base objkey_decode_0xbc4
  have hg2 := stage2_fetch base objkey_decode_0xbc8
  have hg3 := stage2_fetch base objkey_decode_0xbcc
  have hg4 := stage2_fetch base objkey_decode_0xbd0
  have hg5 := stage2_fetch base objkey_decode_0xbd4
  have hg6 := stage2_fetch base objkey_decode_0xbd8
  have hg7 := stage2_fetch base objkey_decode_0xbdc
  have hg8 := stage2_fetch base objkey_decode_0xbe0
  have hg9 := stage2_fetch base objkey_decode_0xbe4
  have hg10 := stage2_fetch base objkey_decode_0xbe8
  have hg11 := stage2_fetch base objkey_decode_0xbec
  have hg12 := stage2_fetch base objkey_decode_0xbf0
  have hg13 := stage2_fetch base objkey_decode_0xbf4
  have hg14 := stage2_fetch base objkey_decode_0xbf8
  have hg15 := stage2_fetch base objkey_decode_0xbfc
  have ht0 := stage2_fetch base objkey_decode_0xc00
  have ht1 := stage2_fetch base objkey_decode_0xc04
  have ht2 := stage2_fetch base objkey_decode_0xc08
  have ht3 := stage2_fetch base objkey_decode_0xc0c
  have ht4 := stage2_fetch base objkey_decode_0xc10
  have ht5 := stage2_fetch base objkey_decode_0xc14
  have ht6 := stage2_fetch base objkey_decode_0xc18
  have ht7 := stage2_fetch base objkey_decode_0xc1c
  have ht8 := stage2_fetch base objkey_decode_0xc20
  have ht9 := stage2_fetch base objkey_decode_0xc24
  have ht10 := stage2_fetch base objkey_decode_0xc28
  have hs0 := stage2_fetch base objkey_decode_0xc2c
  have hs1 := stage2_fetch base objkey_decode_0xc30
  change s.pc = base + 0xba0#64 at hpc
  unfold Run
  wp_step
  have hinv' : InvExceptPC base c entry .objCont { σ with count := 1 } d
      ((s.writeReg64 (Reg.gpr 29#5) 1#64).setPC (base + 2980#64)) := by
    unfold InvExceptPC at hinv ⊢
    rw [ProofLib.State.setPC_setPC]
    exact hinv
  exact obj_key_spec hSlow base c entry { σ with count := 1 } d _ r p 0xba4#64 0xc2c#64 0xc00#64
    128#64 112#64 3528#64 24#64 3504#64 (-48#64) hwf (by simp) (by simp [hrun]) hf1 hf2 hf3 hf4
    hf5 hf6 hf7 (by bv_omega) (by bv_omega) hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg12
    hg13 hg14 hg15 (by decide) ht0 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 (by bv_omega)
    (by bv_omega) hs0 (by rw [BitVec.add_assoc]; exact hs1) (by bv_omega) (by bv_omega) hinv' hp hq (by regs_simp [hx9]) hroom hres
    hcont

end SimdJson.Stage2
