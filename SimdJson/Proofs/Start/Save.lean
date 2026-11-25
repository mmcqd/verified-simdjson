import SimdJson.Proofs.Start.Decodes
import SimdJson.Proofs.Stage2Basic

/-!
# Stage 2 entry: the frame and the callee-saved registers

`sub sp, sp, #432` and the six `stp` that save `x19 .. x30` into `[fp + 256, fp + 352)`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- The prologue's first seven instructions (`0x0` → `0x1c`). -/
theorem st_save_spec {post : State → SepProp → Prop} (base : BitVec 64) (s : State)
    (f : Nat → BitVec 64) (R : SepProp)
    (hpc : s.pc = base) (hrun : s.status = .Running) (halign : s.sp &&& 0xf#64 = 0#64)
    (hnext : ∀ s' : State, s'.pc = base + 0x1c#64 → s'.status = .Running →
      s'.sp = s.sp - 432#64 →
      (∀ r : Reg, r ≠ .sp → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) (returnAddress s) s'
        (savedCells (s.sp - 432#64) (savedReg s) ∗ R) post) :
    SepWP (machineCode base) (returnAddress s) s (savedCells (s.sp - 432#64) f ∗ R) post := by
  have hf0 := stage2_fetch base st_decode_0x0
  have hf1 := stage2_fetch base st_decode_0x4
  have hf2 := stage2_fetch base st_decode_0x8
  have hf3 := stage2_fetch base st_decode_0xc
  have hf4 := stage2_fetch base st_decode_0x10
  have hf5 := stage2_fetch base st_decode_0x14
  have hf6 := stage2_fetch base st_decode_0x18
  have hpc' : s.pc = base + 0x0#64 := by rw [hpc]; simp
  clear hpc
  simp only [savedCells]
  show SepWP (stage2WordsProgram base) _ _ _ _
  sym_block
  suffices hs : SepWP (stage2WordsProgram base) (returnAddress s)
      (((s.writeReg64 Reg.sp (s.sp - 432#64)).setPC (base + 28#64)).setMem _)
      (savedCells (s.sp - 432#64) (savedReg s) ∗ R) post by
    simp only [savedCells, sepConj_assoc] at hs; exact hs
  refine hnext _ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [hrun]
  · simp [Arm64.State.writeReg64_sp]
  · intro r hr; rw [Arm64.State.writeReg64_sp]; cases r <;> first | rfl | exact absurd rfl hr
  · intro i; simp

end SimdJson.Stage2
