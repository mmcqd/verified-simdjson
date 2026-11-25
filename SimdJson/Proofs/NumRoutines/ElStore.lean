import SimdJson.Proofs.NumRoutines.ElExec

/-!
# `.Leisel_lemire_fast`: the two stores (`stp x10, x14|x11, [x4], #16; ret`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- `0x1e0c`: `mov x10, #0x6400000000000000; stp x10, x14, [x4], #16; ret`. -/
theorem el_store14 {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a v w0 w1 : BitVec 64) (R : SepProp)
    (hpc : s.pc = base + 0x1e0c#64) (hrun : s.status = .Running)
    (h4 : s.readReg64 .x4 = a) (hv : s.readReg64 .x14 = v)
    (k : ∀ t, t.pc = s.readReg64 .x30 → t.status = .Running → t.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x4, .x10] → t.readReg64 r = s.readReg64 r) →
      (∀ i, t.readVReg128 i = s.readVReg128 i) → t.readReg64 .x4 = a + 16#64 →
      SepWP (stage2WordsProgram base) tpc t
        ((a ↦₆₄ 0x6400000000000000#64) ∗ ((a + 8#64) ↦₆₄ v) ∗ R) post) :
    SepWP (stage2WordsProgram base) tpc s ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ R) post := by
  have hf0 := stage2_fetch base numr_decode_0x1e0c
  have hf1 := stage2_fetch base numr_decode_0x1e10
  have hf2 := stage2_fetch base numr_decode_0x1e14
  generalize stage2WordsProgram base = prog at *
  sym_block
  refine k _ (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp) (by regs_simp [])
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a4, a10⟩ := hr
  simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10]

/-- `0x1e18`: `mov x10, #0x6400000000000000; stp x10, x11, [x4], #16; ret`. -/
theorem el_store11 {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a v w0 w1 : BitVec 64) (R : SepProp)
    (hpc : s.pc = base + 0x1e18#64) (hrun : s.status = .Running)
    (h4 : s.readReg64 .x4 = a) (hv : s.readReg64 .x11 = v)
    (k : ∀ t, t.pc = s.readReg64 .x30 → t.status = .Running → t.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x4, .x10] → t.readReg64 r = s.readReg64 r) →
      (∀ i, t.readVReg128 i = s.readVReg128 i) → t.readReg64 .x4 = a + 16#64 →
      SepWP (stage2WordsProgram base) tpc t
        ((a ↦₆₄ 0x6400000000000000#64) ∗ ((a + 8#64) ↦₆₄ v) ∗ R) post) :
    SepWP (stage2WordsProgram base) tpc s ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ R) post := by
  have hf0 := stage2_fetch base numr_decode_0x1e18
  have hf1 := stage2_fetch base numr_decode_0x1e1c
  have hf2 := stage2_fetch base numr_decode_0x1e20
  generalize stage2WordsProgram base = prog at *
  sym_block
  refine k _ (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp) (by regs_simp [])
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a4, a10⟩ := hr
  simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10]

end SimdJson.Stage2
