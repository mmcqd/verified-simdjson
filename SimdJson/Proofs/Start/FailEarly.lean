import SimdJson.Proofs.Start.Decodes
import SimdJson.Proofs.Stage2Basic

/-!
# Stage 2 entry: `cbz x3, .Lfail` with no indices

At `0x1c` only the callee-saved registers have been stored; with `n = 0` the function returns
`-1` through `.Lfail` and `.Lepilogue`, handing back the memory it was given (with the saved
registers written into its stack bytes).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem st_fail_early (base : BitVec 64) (c : Call) (entry : State) (s : State) (F : SepProp)
    (idxData : Nat → BitVec 32) (tapeData : Nat → BitVec 64) (strData stackData : List (BitVec 8))
    (hpc : s.pc = base + 0x1c#64) (hrun : s.status = .Running)
    (hsp : s.sp = entry.sp - 432#64) (halign : entry.sp &&& 0xf#64 = 0#64)
    (hx3 : s.readReg64 .x3 = 0#64)
    (h18 : s.readReg64 .x18 = entry.readReg64 .x18)
    (hv : ∀ i : BitVec 5, s.readVReg128 i = entry.readVReg128 i)
    (hmem : savedCells (entry.sp - 432#64) (savedReg entry) ∗ F =
      ReadOnlyMemory c ∗ WritableMemory c entry.sp idxData tapeData strData stackData)
    (hstr : strData.length = c.strbufCap) (hstack : stackData.length = stackBytes)
    (hhold : HoldsIndices idxData c.indices) :
    Run base c entry none s (savedCells (entry.sp - 432#64) (savedReg entry) ∗ F) := by
  have hf0 := stage2_fetch base st_decode_0x1c
  have hfront : SepWP (machineCode base) (base + Stage2Labels.epilogue) s
      (savedCells (entry.sp - 432#64) (savedReg entry) ∗ F)
      (sepPost (fun sm => sm.readReg64 .x0 = (-1 : BitVec 64) ∧ sm.sp = s.sp ∧
          sm.readReg64 .x18 = s.readReg64 .x18 ∧ ∀ i, sm.readVReg128 i = s.readVReg128 i)
        (savedCells (entry.sp - 432#64) (savedReg entry) ∗ F)) := by
    show SepWP (stage2WordsProgram base) (base + 0x19b4#64) _ _ _
    have hf1 := stage2_fetch base stage2_decode_0x19d4
    have hf2 := stage2_fetch base stage2_decode_0x19d8
    generalize savedCells (entry.sp - 432#64) (savedReg entry) ∗ F = P
    wp_step
    sym_block
    wp_done
  unfold Run
  refine SepWP.seq hfront ?_
  intro sm Pm hpcm hrunm ⟨⟨m0, msp, m18, mv⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  have halign' : (entry.sp - 432#64) &&& 0xf#64 = 0#64 := by bv_decide
  have h := SepWP.frame_sepPost (F := F)
    (epilogue_spec base sm (entry.sp - 432#64) (savedReg entry) hpcm hrunm (msp.trans hsp) halign')
  have e : savedReg entry 11 = returnAddress entry := rfl
  rw [e] at h
  refine SepWP.mono h ?_
  intro sf Pf _ _ ⟨⟨h0, hsp', h18', hv', g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29,
    g30⟩, hent'⟩
  refine ⟨idxData, tapeData, strData, stackData, ?_, hstr, hstack, ?_, hhold, ?_⟩
  · rw [← hmem]; exact hent'
  · show (sf.readReg64 .x0).toInt = -1
    rw [h0, m0]; decide
  · refine ⟨?_, h18'.trans (m18.trans h18), ?_, fun i _ _ => (hv' i).trans ((mv i).trans (hv i))⟩
    · rw [hsp']; bv_omega
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption

end SimdJson.Stage2
