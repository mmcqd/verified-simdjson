import SimdJson.Proofs.Start.Decodes
import SimdJson.Proofs.Stage2Basic

/-!
# Stage 2 entry: `cbz x3` and the eight sentinel index entries

`0x1c` → `0x3c`: with `n ≠ 0`, `idx[n .. n + 8) := idx[0]` and `x3 := idx + 4 n`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- Eight consecutive `uint32_t` cells from `a`. -/
def st_cells8 (a : BitVec 64) (g : Nat → BitVec 32) : SepProp :=
  (a ↦₃₂ g 0) ∗ ((a + 4#64) ↦₃₂ g 1) ∗ ((a + 8#64) ↦₃₂ g 2) ∗ ((a + 12#64) ↦₃₂ g 3) ∗
  ((a + 16#64) ↦₃₂ g 4) ∗ ((a + 20#64) ↦₃₂ g 5) ∗ ((a + 24#64) ↦₃₂ g 6) ∗
  ((a + 28#64) ↦₃₂ g 7)

/-- `ldr wt, [xn]`. -/
theorem st_step_ldr32_off0 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt rn : BitVec 5} {v : BitVec 32}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W32 .W32 false (.gpr rt) (.Offset (.gpr rn) 0#64)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad32 a P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) (v.zeroExtend 64)).setPC (base + k'))
      P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr32 (ea := a) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

theorem st_sentinel_spec {post : State → SepProp → Prop} {ret : BitVec 64}
    (base : BitVec 64) (s : State) (I N : BitVec 64) (v0 : BitVec 32) (g : Nat → BitVec 32)
    (R : SepProp)
    (hpc : s.pc = base + 0x1c#64) (hrun : s.status = .Running)
    (hx2 : s.readReg64 .x2 = I) (hx3 : s.readReg64 .x3 = N) (hN : N ≠ 0#64)
    (hload : SepLoad32 I R v0)
    (hnext : ∀ s' : State, s'.pc = base + 0x3c#64 → s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x3, .x9, .x10] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      s'.readReg64 .x3 = I + (N <<< 2) →
      SepWP (machineCode base) ret s' (st_cells8 (I + (N <<< 2)) (fun _ => v0) ∗ R) post) :
    SepWP (machineCode base) ret s (st_cells8 (I + (N <<< 2)) g ∗ R) post := by
  have hf0 := stage2_fetch base st_decode_0x1c
  have hf1 := stage2_fetch base st_decode_0x20
  have hf2 := stage2_fetch base st_decode_0x24
  have hf3 := stage2_fetch base st_decode_0x28
  have hf4 := stage2_fetch base st_decode_0x2c
  have hf5 := stage2_fetch base st_decode_0x30
  have hf6 := stage2_fetch base st_decode_0x34
  have hf7 := stage2_fetch base st_decode_0x38
  show SepWP (stage2WordsProgram base) _ _ _ _
  wp_step
  rw [if_neg (by simpa using hN)]
  wp_step
  refine st_step_ldr32_off0 (k := 0x24#64) (by simp) (by simp [hrun]) hf2 (by regs_simp [hx2])
    (SepLoad32.right hload) rfl ?_
  simp only [BitVec.reduceAdd, st_cells8]
  sym_block
  have ht : BitVec.truncate 32 (BitVec.zeroExtend 64 v0) = v0 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [ht]
  suffices hs : SepWP (stage2WordsProgram base) ret (((((((s.writeReg64 (Reg.gpr 10#5) (I + N <<< 2)).setPC
      (base + 36#64)).writeReg64 (Reg.gpr 9#5) (BitVec.zeroExtend 64 v0)).setPC
      (base + 40#64)).writeReg64 (Reg.gpr 3#5) (I + N <<< 2)).setPC (base + 60#64)).setMem m)
      (st_cells8 (I + N <<< 2) (fun _ => v0) ∗ R) post by
    simp only [st_cells8, sepConj_assoc] at hs; exact hs
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [hrun]
  · simp
  rotate_left
  · intro i; simp
  · regs_simp []
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h3, h9, h10⟩ := hr
  simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ h3, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h9,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ h10]

end SimdJson.Stage2
