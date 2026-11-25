import SimdJson.Proofs.Start.Decodes
import SimdJson.Proofs.Start.Tables
import SimdJson.Proofs.StrInline.Steps

/-!
# Stage 2 entry: the mask block and the table constants

`0xb8` → `0xdc`: the 64-byte mask `[fp + 368, fp + 432)` (`stp q0, q0`; `stp q1, q1`), then
`v18 … v23`, `x21`, `x22` from the table block.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (splat8)

set_option linter.literalFetch false

/-- `ldr xt, [xn, #imm]`. -/
theorem st_step_ldr64_off {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad64 (a + imm) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) v).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr64 (ea := a + imm) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- The four 16-byte cells of the mask block. -/
def st_maskCells (fp : BitVec 64) (a0 a1 a2 a3 : BitVec 128) : SepProp :=
  ((fp + 368#64) ↦₁₂₈ a0) ∗ ((fp + 384#64) ↦₁₂₈ a1) ∗ ((fp + 400#64) ↦₁₂₈ a2) ∗
  ((fp + 416#64) ↦₁₂₈ a3)

theorem st_mask_spec {post : State → SepProp → Prop} {ret : BitVec 64}
    (base : BitVec 64) (s : State) (fp : BitVec 64) (T : BitVec 64) (a0 a1 a2 a3 : BitVec 128)
    (R : SepProp) (hfp : s.sp = fp)
    (hpc : s.pc = base + 0xb8#64) (hrun : s.status = .Running)
    (halign : s.sp &&& 0xf#64 = 0#64)
    (hx7 : s.readReg64 .x7 = T)
    (hT : ∀ off, off + 8 ≤ 13392 → SepLoad64 (T + BitVec.ofNat 64 off) R
      (ByteSlice.readLE st_tb off 8))
    (hnext : ∀ s' : State, s'.pc = base + 0xdc#64 → s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x10, .x21, .x22] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, i ∉ [18#5, 19#5, 20#5, 21#5, 22#5, 23#5] →
        s'.readVReg128 i = s.readVReg128 i) →
      s'.readReg64 .x21 = 100000000#64 → s'.readReg64 .x22 = 10000000000000000#64 →
      s'.readVReg128 18#5 = tableVec 13136 → s'.readVReg128 19#5 = tableVec 13152 →
      s'.readVReg128 20#5 = tableVec 13168 → s'.readVReg128 21#5 = tableVec 13184 →
      s'.readVReg128 22#5 = tableVec 13200 → s'.readVReg128 23#5 = tableVec 13216 →
      SepWP (machineCode base) ret s'
        (st_maskCells fp (s.readVReg128 0#5) (s.readVReg128 0#5) (s.readVReg128 1#5)
          (s.readVReg128 1#5) ∗ R) post) :
    SepWP (machineCode base) ret s (st_maskCells fp a0 a1 a2 a3 ∗ R) post := by
  subst hfp
  have hf0 := stage2_fetch base st_decode_0xb8
  have hf1 := stage2_fetch base st_decode_0xbc
  have hf2 := stage2_fetch base st_decode_0xc0
  have hf3 := stage2_fetch base st_decode_0xc4
  have hf4 := stage2_fetch base st_decode_0xc8
  have hf5 := stage2_fetch base st_decode_0xcc
  have hf6 := stage2_fetch base st_decode_0xd0
  have hf7 := stage2_fetch base st_decode_0xd4
  have hf8 := stage2_fetch base st_decode_0xd8
  show SepWP (stage2WordsProgram base) _ _ _ _
  simp only [st_maskCells]
  sym_block
  have hL : ∀ (off : Nat) (a : BitVec 64), T + BitVec.ofNat 64 off = a →
      off + 8 ≤ 13392 → SepLoad64 a (((s.sp + 368#64) ↦₁₂₈ s.readVReg128 0#5) ∗
        ((s.sp + 384#64) ↦₁₂₈ s.readVReg128 0#5) ∗ ((s.sp + 400#64) ↦₁₂₈ s.readVReg128 1#5) ∗
        ((s.sp + 416#64) ↦₁₂₈ s.readVReg128 1#5) ∗ R) (ByteSlice.readLE st_tb off 8) := by
    intro off a ha hoff; subst ha
    exact SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right (hT off hoff))))
  refine step_ldpq (k := 0xc8#64) (a := T + 13136#64) (by simp) (by simp [hrun]) hf4
    (by regs_simp []) (hL 13136 ((T + 13136#64) + 0#64) (by bv_omega) (by omega)) (hL 13144 ((T + 13136#64) + 0#64 + 8#64) (by bv_omega) (by omega))
    (hL 13152 ((T + 13136#64) + 0#64 + 16#64) (by bv_omega) (by omega)) (hL 13160 ((T + 13136#64) + 0#64 + 16#64 + 8#64) (by bv_omega) (by omega)) rfl ?_
  refine step_ldpq (k := 0xcc#64) (a := T + 13136#64) (by simp) (by simp [hrun]) hf5
    (by regs_simp [ProofLib.State.readReg64_writeVReg128]) (hL 13168 ((T + 13136#64) + 32#64) (by bv_omega) (by omega)) (hL 13176 ((T + 13136#64) + 32#64 + 8#64) (by bv_omega) (by omega))
    (hL 13184 ((T + 13136#64) + 32#64 + 16#64) (by bv_omega) (by omega)) (hL 13192 ((T + 13136#64) + 32#64 + 16#64 + 8#64) (by bv_omega) (by omega)) rfl ?_
  refine step_ldpq (k := 0xd0#64) (a := T + 13136#64) (by simp) (by simp [hrun]) hf6
    (by regs_simp [ProofLib.State.readReg64_writeVReg128]) (hL 13200 ((T + 13136#64) + 64#64) (by bv_omega) (by omega)) (hL 13208 ((T + 13136#64) + 64#64 + 8#64) (by bv_omega) (by omega))
    (hL 13216 ((T + 13136#64) + 64#64 + 16#64) (by bv_omega) (by omega)) (hL 13224 ((T + 13136#64) + 64#64 + 16#64 + 8#64) (by bv_omega) (by omega)) rfl ?_
  refine st_step_ldr64_off (k := 0xd4#64) (a := T + 13136#64) (by simp) (by simp [hrun]) hf7
    (by regs_simp [ProofLib.State.readReg64_writeVReg128]) (hL 13296 ((T + 13136#64) + 160#64) (by bv_omega) (by omega))
    rfl ?_
  refine st_step_ldr64_off (k := 0xd8#64) (a := T + 13136#64) (by simp) (by simp [hrun]) hf8
    (by regs_simp [ProofLib.State.readReg64_writeVReg128]) (hL 13360 ((T + 13136#64) + 224#64) (by bv_omega) (by omega))
    rfl ?_
  rw [st_tv18, st_tv19, st_tv20, st_tv21, st_tv22, st_tv23, st_tw21, st_tw22]
  have vs : ∀ (t : State) (i : BitVec 5) (j : BitVec 5) (v : BitVec 128), i ≠ j →
      (t.writeVReg128 j v).readVReg128 i = t.readVReg128 i := by
    intro t i j v h; rw [ProofLib.State.readVReg128_writeVReg128, if_neg h]
  simp only [BitVec.reduceAdd]
  generalize hS : (((s.writeReg64 (Reg.gpr 10#5) (T + 13136#64)).setPC (base + 200#64)).setMem m) = s0
  have h0pc : s0.status = .Running ∧ s0.sp = s.sp ∧
      (∀ r : Reg, r ≠ Reg.x10 → s0.readReg64 r = s.readReg64 r) ∧
      (∀ i, s0.readVReg128 i = s.readVReg128 i) := by
    subst hS
    refine ⟨by simp [hrun], by simp, fun r hr => ?_, fun i => by simp⟩
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr]
  obtain ⟨g1, g2, g3, g4⟩ := h0pc
  have hm := hnext (((((((((((((s0.writeVReg128 18#5 (tableVec 13136)).writeVReg128 19#5
    (tableVec 13152)).setPC (base + 204#64)).writeVReg128 20#5 (tableVec 13168)).writeVReg128 21#5
    (tableVec 13184)).setPC (base + 208#64)).writeVReg128 22#5 (tableVec 13200)).writeVReg128 23#5
    (tableVec 13216)).setPC (base + 212#64)).writeReg64 (Reg.gpr 21#5) 100000000#64).setPC
    (base + 216#64)).writeReg64 (Reg.gpr 22#5) 10000000000000000#64).setPC (base + 220#64))
  simp only [st_maskCells, sepConj_assoc] at hm
  refine hm (by simp) (by simp [g1]) (by simp [g2]) ?_ ?_ (by regs_simp [])
    (by regs_simp [ProofLib.State.readReg64_writeVReg128]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a10, a21, a22⟩ := hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a21,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a22, ProofLib.State.readReg64_writeVReg128]
    exact g3 r a10
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨b18, b19, b20, b21, b22, b23⟩ := hi
    simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeReg64,
      vs _ _ _ _ b18, vs _ _ _ _ b19, vs _ _ _ _ b20, vs _ _ _ _ b21, vs _ _ _ _ b22,
      vs _ _ _ _ b23, g4]
  all_goals
    simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeReg64,
      ProofLib.State.readVReg128_writeVReg128]
    simp (config := {decide := true}) only [↓reduceIte, ite_true]

end SimdJson.Stage2
