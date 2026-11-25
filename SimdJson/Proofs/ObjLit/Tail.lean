import SimdJson.Proofs.ObjLit.ContLimit

/-!
# Stage 2 objects: the tail of `LIT4` / `LIT_FALSE` in an object

`ol_lit_tail_spec`: `cmp w15, #','; b.ne 1f; OBJ_COMMA_KEY …; 1: ldrb w14, [x25, x15];
cbz w14, .Lfail; b .Lobject_continue` after the literal's tape word was written. The
`OBJ_COMMA_KEY` part is a hypothesis (`hcommaK`), discharged at each site by
`obj_comma_key_spec`. Also `ol_inv_push1`, `ol_after_store`, `ol_lit_mismatch_fail`: the object
versions of `inv_push1`, `lit_after_store`, `lit_mismatch_fail`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)

set_option linter.literalFetch false

/-- What `OBJ_COMMA_KEY` at `base + kc` does for the model state `σ₁` at `.objCont` (the
    conclusion of `obj_comma_key_spec` at a concrete site). -/
def OlCommaKey (base : BitVec 64) (c : Call) (entry : State) (σ₁ : S) (d : Data)
    (kc : BitVec 64) : Prop :=
  ∀ (s : State) (r : Option (Array UInt64 × Array UInt8)), s.pc = base + kc →
    InvExceptPC base c entry .objCont σ₁ d s →
    (∀ h : σ₁.k < c.indices.size, byte (inputOf c.input) c.indices[σ₁.k] = 0x2c) →
    Result (inputOf c.input) (step (inputOf c.input) .objCont σ₁) r →
    Continues base c entry r (step (inputOf c.input) .objCont σ₁) →
    Run base c entry r s (LiveMemory base c entry d)

set_option maxHeartbeats 1000000 in
/-- **The tail of `LIT4` / `LIT_FALSE` in an object** at the site `base + k`, after the literal's
    tape word was written (model state `σ₁`). `w15` is the byte after the literal as the kernel
    read it (input or padding), and the kernel has matched the literal's bytes. -/
theorem ol_lit_tail_spec (base : BitVec 64) (c : Call) (entry : State) (σ₁ : S) (d : Data)
    (s : State) (r : Option (Array UInt64 × Array UInt8)) (k o1 o2 : BitVec 64) (p : Nat)
    (lit : List UInt8) (hwf : c.WellFormed)
    (hpc : s.pc = base + k)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 15#5) 44#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.bCond .NE 164#64))
    (hcommaK : OlCommaKey base c entry σ₁ d (k + 8#64))
    (hf9 : (machineCode base).fetch (base + (k + 168#64)) =
      some (.ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 25#5) (.gpr 15#5) .UXTX 0)))
    (hf10 : (machineCode base).fetch (base + (k + 172#64)) = some (.cbz .W32 false (.gpr 14#5) o1))
    (hf11 : (machineCode base).fetch (base + (k + 176#64)) = some (.b o2))
    (ho1 : base + (k + 172#64) + o1 = base + Stage2Labels.fail)
    (ho2 : base + (k + 176#64) + o2 = base + Stage2Labels.object_continue)
    (hinv : InvExceptPC base c entry .objCont σ₁ d s)
    (hL : 0 < lit.length)
    (hp : (inputOf c.input).idx.getD (σ₁.k - 1) 0 = p)
    (hlit : ∀ i, i < lit.length → SimdJson.Model.Stage2.isScalarByte (lit.getD i 0) = true)
    (hmatch : ∀ i, i < lit.length → padByte c (p + i) = (lit.getD i 0).toBitVec)
    (hx15 : s.readReg64 .x15 = (padByte c (p + lit.length)).zeroExtend 64)
    (hres : Result (inputOf c.input)
      (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
        then .next .objCont σ₁ else .fail) r)
    (hcont : Continues base c entry r
      (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
        then .next .objCont σ₁ else .fail)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv
  have hok := hinv.ok
  have hF := lit_facts c σ₁ p lit hok.k_pos hok.k_le hL hp hlit hmatch
  have hrun : s.status = .Running := by simpa using hinv.running
  have hsz : (inputOf c.input).bytes.size = c.input.size := rfl
  generalize hδ : padByte c (p + lit.length) = δ at hx15
  have hO_end : c.input.size ≤ p + lit.length →
      (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
        then Outcome.next .objCont σ₁ else .fail) = .fail := by
    intro h
    have : SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length) = false := by
      simp [SimdJson.Model.Stage2.terminatedAt, hsz]; omega
    simp [this]
  have hO_in : p + lit.length < c.input.size →
      (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
        then Outcome.next .objCont σ₁ else .fail) =
      (if Stage2Tables.terminator δ.toNat = 1 then .next .objCont σ₁ else .fail) := by
    intro h
    have hb : (byte (inputOf c.input) (p + lit.length)).toNat = δ.toNat := by
      rw [← hδ, padByte_lt c h]; simp
    simp [hF.spells h, SimdJson.Model.Stage2.terminatedAt, SimdJson.Model.Stage2.isTerminator,
      hsz, h, hb]
  unfold Run
  wp_step
  simp only [BitVec.add_assoc]
  wp_step
  by_cases hc : δ = 44#8
  · -- `,`: `OBJ_COMMA_KEY`
    have hc1 : ¬ ((BitVec.zeroExtend 32 δ != 44#32) = true) := by subst hc; decide
    rw [if_neg hc1]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hinv' : InvExceptPC base c entry .objCont σ₁ d
        ((((s.setPState (subsPState32 (BitVec.zeroExtend 32 δ) 44#32)).setPC
          (base + (k + 8#64))))) := by
      unfold InvExceptPC
      exact inv_frame hinv (by simp) (by simp [hrun]) (by simp) (fun r _ => by simp)
        (fun i => by simp)
    by_cases hend : c.input.size ≤ p + lit.length
    · have hlast := hF.last hend
      have hstep : step (inputOf c.input) .objCont σ₁ = .fail := by
        simp only [step, next_none (c := c) (σ := σ₁) (by omega)]
      rw [hO_end hend] at hres
      rw [result_fail hres] at hcont ⊢
      refine hcommaK _ none (by simp) hinv' (fun h => absurd h (by omega))
        (by rw [hstep]; exact Result.fail) ?_
      intro ctl' σ' d' s' hreach
      rw [hstep] at hreach
      cases hreach
    · have hin : p + lit.length < c.input.size := by omega
      have hb : byte (inputOf c.input) (p + lit.length) = 0x2c := by
        apply UInt8.toBitVec_inj.mp
        rw [← padByte_lt c hin, hδ, hc]; rfl
      have hO : (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
          then Outcome.next .objCont σ₁ else .fail) = .next .objCont σ₁ := by
        rw [hO_in hin, hc]; rfl
      rw [hO] at hres hcont
      refine hcommaK _ r (by simp) hinv' ?_ (result_next hres)
        (fun ctl' σ' d' s' hr hi => hcont _ _ _ _ (Reach.later hr) hi)
      intro h
      rw [hF.next hin (by rw [hb]; rfl) h, hb]
  · have hc1 : (BitVec.zeroExtend 32 δ != 44#32) = true := by simp; bv_decide
    rw [if_pos hc1]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hR : ∀ r : Reg, (s.setPC (ctlPC base (inputOf c.input) .objCont)).readReg64 r =
        s.readReg64 r := fun r => by simp
    have h25 : s.readReg64 .x25 = c.tables + 256#64 := by rw [← hR]; exact hinv.x25
    have hδ64 : δ.zeroExtend 64 = BitVec.ofNat 64 δ.toNat := by
      apply BitVec.eq_of_toNat_eq; simp
    refine step_ldrb_reg (by simp) (by simp [hrun]) hf9 (by regs_simp [h25])
      (by regs_simp [hx15, hδ64]) (load_term base c entry d δ.toNat δ.isLt) rfl ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have ht01 : Stage2Tables.terminator δ.toNat = 0 ∨ Stage2Tables.terminator δ.toNat = 1 := by
      unfold Stage2Tables.terminator; split <;> simp
    wp_step
    have hx18 : s.readReg64 .x18 = entry.readReg64 .x18 := by rw [← hR]; exact hinv.x18
    have hsp : s.sp = entry.sp - 432#64 := by simpa using hinv.sp
    rcases ht01 with ht | ht
    · -- not a terminator: `.Lfail`; the model fails too
      have hr : r = none := by
        by_cases hend : c.input.size ≤ p + lit.length
        · rw [hO_end hend] at hres; exact result_fail hres
        · rw [hO_in (by omega), ht] at hres; exact result_fail hres
      subst hr
      rw [ht]
      exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp]) hinv.sp_aligned
        (by simp [hx18]) (fun i h1 h2 => by simpa using hinv.vregs i h1 h2) hinv.sized
    · rw [ht]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      have hne : ¬ ((BitVec.zeroExtend 64 (BitVec.ofNat 8 1) == 0#64) = true) := by decide
      rw [if_neg hne]
      wp_step
      have hinv5 := inv_frame (s' := (((s.writeReg64 (Reg.gpr 14#5) 1#64).setPState
          (subsPState32 (BitVec.zeroExtend 32 δ) 44#32)).setPC
          (base + Stage2Labels.object_continue))) hinv (by simp [ctlPC]) (by simp [hrun]) (by simp)
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.1]) (fun i => by simp)
      by_cases hend : c.input.size ≤ p + lit.length
      · rw [hO_end hend] at hres
        rw [result_fail hres]
        exact obj_cont_limit hwf hinv5 (hF.last hend)
      · rw [hO_in (by omega), ht] at hcont
        exact hcont _ _ _ _ (Reach.here _ _) hinv5

end SimdJson.Stage2
