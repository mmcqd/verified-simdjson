import SimdJson.Proofs.Start.RootLit

/-!
# Stage 2 entry: a root number

`cmp w10, #'-'; cset w11, eq; mov w15, #2; bl .Lnum_generic; b .Ldocument_end` (`0x18c0`),
against the contract of `.Lnum_generic` (`GenericRoutineStatement`, `root := true`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  initial pushNumber genericNumber)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- `InvExceptPC` at `.docEnd` survives writes to temporaries, flags and `x30`. -/
theorem st_invx_move30 {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s s' : State} (hinv : InvExceptPC base c entry .docEnd σ d s)
    (hrun' : s'.status = .Running) (hsp' : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) :
    InvExceptPC base c entry .docEnd σ d s' := by
  have ht := st_invx_move (s' := s'.writeReg64 .x30 (s.readReg64 .x30)) hinv (by simp [hrun'])
    (by simp [hsp']) ?_ (fun i => by simp [hv])
  · unfold InvExceptPC at ht ⊢
    refine inv_congr_x30 (Or.inr (Or.inr rfl)) ht (by simp) (by simp [hrun']) (by simp) ?_
      (fun i => by simp)
    intro r hr
    have h30 : r ≠ .x30 := by intro h; subst h; simp at hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h30]
  · intro r hr
    by_cases h30 : r = .x30
    · subst h30; regs_simp []
    · rw [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h30]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      exact hregs r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
        hr.2.2.2.2.2.2, h30])

set_option maxHeartbeats 1000000 in
theorem st_root_number (hGen : GenericRoutineStatement) (base : BitVec 64) (c : Call)
    (entry : State) (d : Data) (s : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (O : Outcome) (hwf : c.WellFormed) (hpc : s.pc = base + 0x18c0#64)
    (hinv : InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s)
    (hp : p < c.input.size) (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx10 : s.readReg64 .x10 = (byte (inputOf c.input) p).toBitVec.zeroExtend 64)
    (hsome : ∀ dn, genericNumber (inputOf c.input) p true = some dn →
      O = .next .docEnd (pushNumber (st_σ1 (inputOf c.input)) dn))
    (hnone : genericNumber (inputOf c.input) p true = none → O = .fail)
    (hres : Result (inputOf c.input) O r) (hcont : Continues base c entry r O) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hinv0 := hinv
  unfold InvExceptPC at hinv0
  have hrun : s.status = .Running := by have := hinv0.running; simpa using this
  have hf0 := stage2_fetch base st_decode_0x18c0
  have hf1 := stage2_fetch base st_decode_0x18c4
  have hf2 := stage2_fetch base st_decode_0x18c8
  have hf3 := stage2_fetch base st_decode_0x18cc
  have hf4 := stage2_fetch base st_decode_0x18d0
  generalize hB : byte (inputOf c.input) p = b at *
  unfold Run
  wp_step
  wp_step
  wp_step
  refine step_bl (by simp) (by simp [hrun]) hf3 ?_
  refine hGen base c entry .docEnd (st_σ1 (inputOf c.input)) d _ r p true hwf
    (Or.inr (Or.inr rfl)) ?_ (by simp [Stage2Labels.num_generic]) (by simp [initial]) hp
    (by regs_simp [hx9]) ?_ (by regs_simp []) ?_
  · refine st_invx_move30 hinv (by simp [hrun]) (by simp) ?_ (fun i => by simp)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.2.2,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.2.1,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.1]
  · regs_simp []
    rw [hB]
    by_cases h : b = 0x2d
    · subst h; rfl
    · have hne : (BitVec.zeroExtend 32 b.toBitVec != 45#32) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h'; apply h; apply UInt8.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h'
        simp at this; simpa using this
      rw [if_pos hne]
      simp [h]
  · regs_simp []
    unfold RoutineReturns
    cases hg : genericNumber (inputOf c.input) p true with
    | none =>
      simp only [Option.map_none]
      rw [hnone hg] at hres
      exact result_fail hres
    | some dn =>
      simp only [Option.map_some]
      intro d' s' hinv' hpc'
      have hO := hsome dn hg
      rw [hO] at hcont
      have hrun' : s'.status = .Running := by
        unfold InvExceptPC at hinv'; have := hinv'.running; simpa using this
      refine step_b (by rw [hpc']; simp [BitVec.add_assoc]) hrun' hf4 ?_
      unfold InvExceptPC at hinv'
      have hdoc : s'.setPC (base + 0x18d0#64 + 0xac#64) =
          s'.setPC (ctlPC base (inputOf c.input) .docEnd) := by
        simp only [ctlPC, Stage2Labels.document_end, BitVec.add_assoc, BitVec.reduceAdd]
      rw [hdoc]
      exact hcont _ _ _ _ (Reach.here _ _) hinv'

end SimdJson.Stage2
