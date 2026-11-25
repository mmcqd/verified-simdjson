import SimdJson.Proofs.Start.Decodes
import SimdJson.Proofs.Stage2Basic

/-!
# Stage 2 entry: the end of the input and the first backslash

`0x3c` → `0x68`: `x1 := buf + len`, `ldp x6, x8, [x6]` (bitmap address, `bs_start`), and
`x8 :=` the exact position of the first backslash (`bs_start + ctz word`) or `len`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- The value the prologue leaves in `x8`. -/
def st_x8 (X0 X1 B W : BitVec 64) : BitVec 64 :=
  if B = -1#64 then X0 + X1 - X0 else B + BitVec.ofNat 64 (countLeadingZeros (reverseBits W))

theorem st_bs_spec {post : State → SepProp → Prop} {ret : BitVec 64}
    (base : BitVec 64) (s : State) (E BM B W : BitVec 64) (R : SepProp)
    (hpc : s.pc = base + 0x3c#64) (hrun : s.status = .Running)
    (hx6 : s.readReg64 .x6 = E)
    (hload : B ≠ -1#64 → SepLoad64 (BM + ((B >>> 6) <<< 3)) R W)
    (hnext : ∀ s' : State, s'.pc = base + 0x68#64 → s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x1, .x6, .x8, .x9] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      s'.readReg64 .x1 = s.readReg64 .x0 + s.readReg64 .x1 →
      s'.readReg64 .x6 = BM →
      s'.readReg64 .x8 = st_x8 (s.readReg64 .x0) (s.readReg64 .x1) B W →
      SepWP (machineCode base) ret s' ((E ↦₆₄ᵣ BM) ∗ ((E + 8#64) ↦₆₄ᵣ B) ∗ R) post) :
    SepWP (machineCode base) ret s ((E ↦₆₄ᵣ BM) ∗ ((E + 8#64) ↦₆₄ᵣ B) ∗ R) post := by
  have hf0 := stage2_fetch base st_decode_0x3c
  have hf1 := stage2_fetch base st_decode_0x40
  have hf2 := stage2_fetch base st_decode_0x44
  have hf3 := stage2_fetch base st_decode_0x48
  have hf4 := stage2_fetch base st_decode_0x4c
  have hf5 := stage2_fetch base st_decode_0x50
  have hf6 := stage2_fetch base st_decode_0x54
  have hf7 := stage2_fetch base st_decode_0x58
  have hf8 := stage2_fetch base st_decode_0x5c
  have hf9 := stage2_fetch base st_decode_0x60
  have hf10 := stage2_fetch base st_decode_0x64
  show SepWP (stage2WordsProgram base) _ _ _ _
  generalize hX0 : s.readReg64 .x0 = X0 at *
  generalize hX1 : s.readReg64 .x1 = X1 at *
  wp_step
  wp_step
  wp_step
  wp_step
  by_cases hB : B = -1#64
  · rw [if_pos (by subst hB; decide)]
    wp_step
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp [hrun]
    · simp
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h6, h8, h9⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ h1, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h6,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ h8, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h9]
    · intro i; simp
    · regs_simp []
    · regs_simp []
    · regs_simp [st_x8, hB]
  · have hB' : ¬ ((B + 1#64 == 0#64) = true) := by
      simp only [beq_iff_eq]; intro h; apply hB; bv_omega
    rw [if_neg hB']
    wp_step
    refine step_ldr64_reg_lsl3 (k := 0x50#64) (a := BM) (b := B >>> 6) (by simp)
      (by simp [hrun]) hf5 (by regs_simp []) (by regs_simp [])
      (SepLoad64.right (SepLoad64.right (hload hB))) rfl ?_
    simp only [BitVec.reduceAdd]
    wp_step
    wp_step
    wp_step
    wp_step
    rw [← ProofLib.reverseBits_eq_reverse, ← ProofLib.ofNat_countLeadingZeros64]
    refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp
    · simp [hrun]
    · simp
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨h1, h6, h8, h9⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ h1, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h6,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ h8, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h9]
    · intro i; simp
    · regs_simp []
    · regs_simp []
    · regs_simp [st_x8, hB]

end SimdJson.Stage2
