import SimdJson.Proofs.ArrNum.ElSites
import SimdJson.Proofs.NumRoutines.GenDecodes

/-!
# The array number handler: label `9:` (`0x8e4`)

`bl .Lnum_generic0; b .Larray_continue`: `.Lnum_generic0` is `mov w15, #0` before
`.Lnum_generic`, whose contract (`GenericRoutineStatement`, `root := false`) computes
`genericNumber`, which is the model's `numberValue` (`generic_number`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue genericNumber)
open SimdJson.Stage2.NumMant (numRd numRd_lt negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem an_generic (hGen : GenericRoutineStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (s : State)
    (hpc : s.pc = base + 0x8e4#64) (hk : AnKeeps s₀ s)
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hp := hctx.p_lt
  have hx9 := hctx.x9 hk
  have hrun := hk.1
  have hf0 := stage2_fetch base numr_decode_0x1eb0
  unfold Run
  refine step_bl hpc hrun (stage2_fetch base an_decode_0x8e4) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  have hG := SimdJson.Proofs.generic_number (inputOf c.input) p false hp hctx.wf.size_lt_2GiB
  refine hGen base c entry .arrCont σ d _ r p false hctx.wf (Or.inl rfl) (an_inv_cont hctx ?_)
    (by simp) hctx.room hp (by regs_simp [hx9]) ?_ (by regs_simp []) ?_
  · an_keeps hk
  · regs_simp [hx11]
    unfold negBit
    rw [numRd_lt c hp]
  · unfold RoutineReturns
    cases hS : genericNumber (inputOf c.input) p false with
    | none => exact hctx.none_of (hG.symm.trans hS)
    | some dn =>
      intro d' s' hinv' hpc'
      have hrt : s'.status = .Running := by have := hinv'.running; simpa using this
      refine step_b (by rw [hpc']; regs_simp []) hrt (stage2_fetch base an_decode_0x8e8) ?_
      exact an_after_cont base c entry σ d' _ r p dn hctx.wf hctx.cls (an_except_setPC _ hinv')
        (by simp [Stage2Labels.array_continue, BitVec.add_assoc]) (Or.inl (hG.symm.trans hS))
        hctx.res hctx.cont

end SimdJson.Stage2
