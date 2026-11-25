import SimdJson.Exe.ReadPhase.Blocks1
import SimdJson.Exe.ReadPhase.Blocks2

/-!
# Read phase: from the loader's state to the first grow; the exit for a too-large input
-/

namespace SimdJson.Exe.ReadPhase

open Arm64 Arm64.Process ProofLib SimdJson.Generated

set_option linter.literalFetch false

/-- `_start` reaches `.Lexe_grow` with an empty buffer. -/
theorem start_step {inputs : ProcessInputs} {s0 : State} (h : Started inputs s0) (R : SepProp)
    (hR : s0.mem ⊨ R) : ∃ s, Steps exeProgram s0 s ∧ AtGrow inputs s0.sp R 0 0 s := by
  have hb : buf inputs 0 0 = [] := by simp [buf]
  have hm : s0.mem ⊨ (ExeLabels.imageEnd ↦ₛ buf inputs 0 0) ∗ R := by
    rw [hb, pointsToBytes_nil, emp_sepConj]; exact hR
  obtain ⟨s, hst, hpc, hrun, Pf, hmf, hpost⟩ := run_block (start_spec s0 _ h.pc h.running) hm h.code
  obtain ⟨rfl, ⟨hmem, hfs, hbrk, hbs, hph, htr, hsp⟩, h19, h20, h22⟩ := hpost
  have hz : ExeLabels.imageEnd + BitVec.ofNat 64 0 = ExeLabels.imageEnd := by decide
  refine ⟨s, hst,
    { running := hrun, sp := hsp, brkStart := hbs.trans h.brkStart,
      trace := htr.trans h.trace, code := hst.codeLoaded h.code, stdin := ?_, fd0 := ?_,
      x19 := ?_, x20 := h20, x22 := h22, brk := ?_, physMem := ?_, memory := hmf, heap := ?_,
      len_le := Nat.zero_le _, len_lt := by decide, z_mod := rfl, pc := hpc,
      full := Or.inr ⟨rfl, rfl⟩ }⟩
  · rw [hfs, h.fs]; rfl
  · rw [hfs, h.fs]; simp [initFsState, FsState.setFd, stdinFd]
  · rw [h19, h.brk]; decide
  · rw [hbrk, h.brk, hz]
  · rw [hph, h.physMem]; rfl
  · rw [hz]; exact heapFree_of_mem h.heap (fun b => by rw [hmem])

/-- At the `svc` of `.Lexe_exit` with `x0 = 2`, for an input of 2 GiB or more, nothing written:
    the run finishes as `Correct` asks. -/
theorem exit_finishes {inputs : ProcessInputs} {s : State} (hpc : s.pc = 0x400154#64)
    (hrun : s.status = .Running) (hx0 : s.readReg64 .x0 = 2#64) (hx8 : s.readReg64 .x8 = 94#64)
    (htr : s.trace = []) (hL : exeProgram.CodeLoaded s.mem)
    (hM : 2 ^ 31 ≤ inputs.stdin.length) : Finishes inputs s := by
  have hf := rp_fetch (pc := 0x400154#64) rp_decode_0x154
  refine ⟨_, step_one hrun (hpc ▸ hf) hL, Or.inl ⟨2#64, ?_, ?_⟩⟩
  · rw [rp_svc_exit hx8]; simp [execExit, hx0]
  · rw [rp_svc_exit hx8]
    have htr' : (execExit s).trace = [] := by simp [execExit, htr]
    rw [GoodExit, htr']
    refine ⟨rfl, ?_⟩
    have hsz : (toByteArray inputs.stdin).size = inputs.stdin.length := by
      simp [toByteArray, ByteArray.size]
    unfold Correct
    rw [if_pos (by rw [hsz]; exact hM)]
    exact ⟨rfl, rfl⟩

end SimdJson.Exe.ReadPhase
