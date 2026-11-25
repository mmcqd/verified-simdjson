import SimdJson.Proofs.ObjNum.LongTail

/-!
# Numbers in objects: `9:` (`0x14e4`)

`bl .Lnum_generic0; b .Lobject_continue`: `.Lnum_generic0` is `mov x15, #0` before
`.Lnum_generic`, whose contract (`hGen`, `root := false`) and `generic_number` give the model's
step.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue genericNumber)
open SimdJson.Stage2.NumMant (numRd negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 1000000 in
/-- **`9:`**: the generic parser. -/
theorem on_gen (hGen : GenericRoutineStatement) {base : BitVec 64} {c : Call} {entry : State}
    {p : Nat} {σ : S} {r : Option (Array UInt64 × Array UInt8)} {d : Data}
    (hS : OnSetup base c entry p σ r) : OnGen base c entry p σ r d := by
  intro s hpc hrun hinv hx9 hx11
  have f0 := stage2_fetch base onum_decode_0x14e4
  have f1 := stage2_fetch base onum_decode_0x1eb0
  have f2 := stage2_fetch base onum_decode_0x14e8
  have hgn := SimdJson.Proofs.generic_number (inputOf c.input) p false hS.hp hS.wf.size_lt_2GiB
  unfold Run
  refine step_bl hpc hrun f0 ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine hGen base c entry .objCont σ d _ r p false hS.wf (Or.inr (Or.inl rfl)) ?_ (by simp)
    hS.room hS.hp (by regs_simp [hx9]) (by regs_simp [hx11]; exact on_negBit c p hS.hp)
    (by regs_simp []) ?_
  · refine on_keep (Or.inr (Or.inl rfl)) hinv (by simp [hrun]) (by simp) (fun r hr => ?_)
      (fun i _ => by simp)
    have h30 : r ≠ .x30 := by intro h; subst h; simp at hr
    have h15 : r ≠ .x15 := by intro h; subst h; simp at hr
    simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h30,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ h15]
  · cases hg : genericNumber (inputOf c.input) p false with
    | none =>
      rw [hg] at hgn
      exact hS.r_none hgn.symm
    | some dn =>
      rw [hg] at hgn
      intro d' t hinvt hpct
      have hrun' : t.status = .Running := by simpa [InvExceptPC] using hinvt.running
      refine step_b (a := base + 0x14e8#64) (by rw [hpct]; regs_simp []) hrun' f2 ?_
      have hinv' : Inv base c entry .objCont (pushNumber σ dn) d'
          (t.setPC (base + 0x14e8#64 + 712#64)) := by
        have h : base + 0x14e8#64 + 712#64 = ctlPC base (inputOf c.input) .objCont := by
          simp only [ctlPC]; bv_omega
        rw [h]; exact hinvt
      exact hS.cont _ _ _ _ (by rw [hS.step_some hgn.symm]; exact Reach.here _ _) hinv'

end SimdJson.Stage2
