import SimdJson.Proofs.Start.Decodes
import SimdJson.Proofs.Stage2Basic

/-!
# Stage 2 entry: the constant registers

`0x68` → `0xb8`: `x16`, `x17`, `x4`, `x28`, `x19`, `x20`, `x23` … `x27`, `x29`, and the NEON
constants `v16`, `v17`, `v24`, `v25` (and `v0`, `v1` for the mask stores).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (splat8)

set_option linter.literalFetch false

theorem st_consts_spec {post : State → SepProp → Prop} {ret : BitVec 64}
    (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x68#64) (hrun : s.status = .Running)
    (hnext : ∀ s' : State, s'.pc = base + 0xb8#64 → s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x4, .x16, .x17, .x19, .x20, .x23, .x24, .x25, .x26, .x27, .x28, .x29] →
        s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 16#5, 17#5, 24#5, 25#5] →
        s'.readVReg128 i = s.readVReg128 i) →
      s'.readReg64 .x4 = s.readReg64 .x4 + 8#64 →
      s'.readReg64 .x16 = s.readReg64 .x4 → s'.readReg64 .x17 = s.readReg64 .x4 →
      s'.readReg64 .x28 = s.readReg64 .x5 →
      s'.readReg64 .x19 = 0x2200000000000000#64 → s'.readReg64 .x20 = 0x6c00000000000000#64 →
      s'.readReg64 .x29 = 0#64 → s'.readReg64 .x23 = 0x00000001000a0064#64 →
      s'.readReg64 .x24 = s.sp + 128#64 → s'.readReg64 .x25 = s.readReg64 .x7 + 256#64 →
      s'.readReg64 .x26 = 0x6400000000000000#64 → s'.readReg64 .x27 = s.readReg64 .x7 + 1952#64 →
      s'.readVReg128 16#5 = splat8 0x30#8 → s'.readVReg128 17#5 = splat8 10#8 →
      s'.readVReg128 24#5 = splat8 0x1f#8 → s'.readVReg128 25#5 = splat8 0xff#8 →
      s'.readVReg128 0#5 = 0#128 → s'.readVReg128 1#5 = splat8 0x20#8 →
      SepWP (machineCode base) ret s' P post) :
    SepWP (machineCode base) ret s P post := by
  have hf0 := stage2_fetch base st_decode_0x68
  have hf1 := stage2_fetch base st_decode_0x6c
  have hf2 := stage2_fetch base st_decode_0x70
  have hf3 := stage2_fetch base st_decode_0x74
  have hf4 := stage2_fetch base st_decode_0x78
  have hf5 := stage2_fetch base st_decode_0x7c
  have hf6 := stage2_fetch base st_decode_0x80
  have hf7 := stage2_fetch base st_decode_0x84
  have hf8 := stage2_fetch base st_decode_0x88
  have hf9 := stage2_fetch base st_decode_0x8c
  have hf10 := stage2_fetch base st_decode_0x90
  have hf11 := stage2_fetch base st_decode_0x94
  have hf12 := stage2_fetch base st_decode_0x98
  have hf13 := stage2_fetch base st_decode_0x9c
  have hf14 := stage2_fetch base st_decode_0xa0
  have hf15 := stage2_fetch base st_decode_0xa4
  have hf16 := stage2_fetch base st_decode_0xa8
  have hf17 := stage2_fetch base st_decode_0xac
  have hf18 := stage2_fetch base st_decode_0xb0
  have hf19 := stage2_fetch base st_decode_0xb4
  show SepWP (stage2WordsProgram base) _ _ _ _
  generalize hX4 : s.readReg64 .x4 = X4 at *
  generalize hX5 : s.readReg64 .x5 = X5 at *
  generalize hX7 : s.readReg64 .x7 = X7 at *
  generalize hSP : s.sp = SP at *
  sym_block
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  have vs : ∀ (t : State) (i : BitVec 5) (j : BitVec 5) (v : BitVec 128), i ≠ j →
      (t.writeVReg128 j v).readVReg128 i = t.readVReg128 i := by
    intro t i j v h; rw [ProofLib.State.readVReg128_writeVReg128, if_neg h]
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [hrun]
  · simp [hSP]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a4, a16, a17, a19, a20, a23, a24, a25, a26, a27, a28, a29⟩ := hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem,
      ProofLib.State.readReg64_writeVReg128, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a16, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a17, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a19, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a20, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a23, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a24, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a25, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a26, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a27, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a28, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a29]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨b0, b1, b16, b17, b24, b25⟩ := hi
    simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_setMem,
      vs _ _ _ _ b0, vs _ _ _ _ b1, vs _ _ _ _ b16, vs _ _ _ _ b17, vs _ _ _ _ b24, vs _ _ _ _ b25,
      ProofLib.State.readVReg128_writeReg64]
  all_goals first
    | (regs_simp [ProofLib.State.readReg64_writeVReg128]; done)
    | (simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_setMem,
        ProofLib.State.readVReg128_writeVReg128, ProofLib.State.readVReg128_writeReg64]
       simp (config := {decide := true}) only [↓reduceIte]
       try decide)

end SimdJson.Stage2
