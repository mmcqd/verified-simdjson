import SimdJson.Proofs.ObjCont.NotComma

/-!
# Stage 2 objects: the `"` test after `,` in `OBJ_CONT`

`cmp w10, #0x22; b.ne .Lfail` at `a + 28 … a + 32` of an `OBJ_CONT` expansion at `base + a`
(site-generic), after the second `NEXT`: a key's opening quote goes on to `OBJ_KEY` at `a + 36`
(a hypothesis, discharged per site with `obj_key_spec`); anything else, including a sentinel
(`[` or `{`), fails.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- What the model does after the `,` of `.objCont`: the next index entry must be a key. -/
def oc_afterComma (inp : Input) (σ : S) : Outcome :=
  match SimdJson.Model.Stage2.next inp { σ with k := σ.k + 1, count := σ.count + 1 } with
  | none => .fail
  | some (p, b, s) => if b == 0x22 then SimdJson.Model.Stage2.key inp s p else .fail

/-- The `OBJ_KEY` part of an `OBJ_CONT` expansion at `base + a` (its `STRING` at `a + 36`), as a
    hypothesis on the site. -/
def oc_KeyAt (base : BitVec 64) (c : Call) (entry : State) (a : BitVec 64) : Prop :=
  ∀ (σ : S) (d : Data) (s : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat),
    s.pc = base + (a + 36#64) → s.status = .Running →
    InvExceptPC base c entry .objCont σ d s →
    (inputOf c.input).idx.getD (σ.k - 1) 0 = p → byte (inputOf c.input) p = 0x22 →
    s.readReg64 .x9 = BitVec.ofNat 64 p → σ.str.size + 3 ≤ 3 * (p + 1) →
    Result (inputOf c.input) (SimdJson.Model.Stage2.key (inputOf c.input) σ p) r →
    Continues base c entry r (SimdJson.Model.Stage2.key (inputOf c.input) σ p) →
    Run base c entry r s (LiveMemory base c entry d)

set_option maxHeartbeats 1000000 in
/-- **The `"` test of `OBJ_CONT`** at `base + (a + 28)`, from the state `s3` after `,` and the
    second `NEXT` (index entry `σ.k + 1`), where `s0` is at `.objCont` for `σ` and `σ.k` is the
    `,`. -/
theorem oc_quote_spec (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s0 s3 : State) (r : Option (Array UInt64 × Array UInt8)) (a o2 : BitVec 64)
    (hwf : c.WellFormed) (hkey : oc_KeyAt base c entry a)
    (hinv : Inv base c entry .objCont σ d s0) (hlt : σ.k < c.indices.size)
    (hf0 : (machineCode base).fetch (base + (a + 28#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 34#12 false))
    (hf1 : (machineCode base).fetch (base + (a + 32#64)) = some (.bCond .NE o2))
    (ho2 : base + (a + 32#64) + o2 = base + Stage2Labels.fail)
    (hpc : s3.pc = base + (a + 28#64)) (hrun : s3.status = .Running) (hsp : s3.sp = s0.sp)
    (hv : ∀ i, s3.readVReg128 i = s0.readVReg128 i)
    (hk3 : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10, .x29] → s3.readReg64 r = s0.readReg64 r)
    (h2 : s3.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1 + 1)))
    (h9 : s3.readReg64 .x9 = BitVec.ofNat 64 (idxFinal c (σ.k + 1)).toNat)
    (h10 : s3.readReg64 .x10 =
      (byte (inputOf c.input) (idxFinal c (σ.k + 1)).toNat).toBitVec.zeroExtend 64)
    (h29 : s3.readReg64 .x29 = BitVec.ofNat 64 (σ.count + 1))
    (hres : Result (inputOf c.input) (oc_afterComma (inputOf c.input) σ) r)
    (hcont : Continues base c entry r (oc_afterComma (inputOf c.input) σ)) :
    SepWP (machineCode base) (returnAddress entry) s3 (LiveMemory base c entry d)
      (FinalPost c entry r) := by
  have hok := hinv.ok
  have halign := hinv.sp_aligned
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hn0 : 0 < c.indices.size := by omega
  have hx18 : s3.readReg64 .x18 = entry.readReg64 .x18 := (hk3 .x18 (by simp)).trans hinv.x18
  have hroot := hok.root_open (by simp)
  rw [idx_getD_eq c hn0] at hroot
  have hsentinel : ¬ σ.k + 1 < c.indices.size →
      byte (inputOf c.input) (idxFinal c (σ.k + 1)).toNat = 0x5b ∨
      byte (inputOf c.input) (idxFinal c (σ.k + 1)).toNat = 0x7b := by
    intro hlt2
    have hpk : (idxFinal c (σ.k + 1)).toNat = c.indices[0] := by
      rw [idxFinal_toNat c hwf _ hn0]
      simp only [hlt2, ite_false, Array.getD, dif_pos hn0]
      rfl
    rw [hpk]; exact hroot
  have hpk : ∀ hlt2 : σ.k + 1 < c.indices.size,
      (idxFinal c (σ.k + 1)).toNat = c.indices[σ.k + 1] := by
    intro hlt2
    rw [idxFinal_toNat c hwf _ hn0]
    simp only [hlt2, ite_true, Array.getD, dif_pos hlt2]
    rfl
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  generalize hB : byte (inputOf c.input) (idxFinal c (σ.k + 1)).toNat = b at *
  by_cases hq : b = 0x22
  · -- a key
    have hlt2 : σ.k + 1 < c.indices.size := by
      refine Classical.byContradiction fun hlt2 => ?_
      rcases hsentinel hlt2 with h | h <;> rw [hq] at h <;> exact absurd h (by decide)
    have hc : ¬ (BitVec.zeroExtend 32 b.toBitVec != 34#32) = true := by rw [hq]; decide
    rw [if_neg hc]
    rw [hpk hlt2] at hB h9
    have hnx : SimdJson.Model.Stage2.next (inputOf c.input)
        { σ with k := σ.k + 1, count := σ.count + 1 } =
        some (c.indices[σ.k + 1], byte (inputOf c.input) c.indices[σ.k + 1],
          { σ with k := σ.k + 1 + 1, count := σ.count + 1 }) :=
      next_some (σ := { σ with k := σ.k + 1, count := σ.count + 1 }) hlt2
    simp only [oc_afterComma, hnx, hB, hq, beq_self_eq_true, ite_true] at hres hcont
    have hm1 := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hlt
    have hm2 := idx_getD_lt c (a := σ.k) (b := σ.k + 1) (by omega) hlt2
    rw [idx_getD_eq c hlt2] at hm2
    have hstr := hok.str_room
    simp only [pendingStrBytes] at hstr
    have hok' : StateOk c (inputOf c.input) .objCont
        { σ with k := σ.k + 1 + 1, count := σ.count + 1 } := by
      have hroom := hok.tape_room
      simp only [pendingWords] at hroom
      refine ⟨by simp, by show σ.k + 1 + 1 ≤ c.indices.size; omega,
        by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
        by simp; have := hok.count_le; omega, ?_, hok.bs_le,
        bs_first_of hok _ (by simp; omega) (by simp; omega),
        fun p hp => by simp at hp,
        fun _ => (hok.chain (by simp)).mono_k (by simp; omega), fun _ => hok.root_open (by simp)⟩
      simp only [pendingStrBytes, Nat.add_sub_cancel]
      rw [idx_getD_eq c hlt2]
      omega
    refine hkey _ d _ r c.indices[σ.k + 1] (by simp [BitVec.add_assoc]) (by simp [hrun]) ?_
      (by show (inputOf c.input).idx.getD (σ.k + 1 + 1 - 1) 0 = _
          rw [show σ.k + 1 + 1 - 1 = σ.k + 1 by omega, idx_getD_eq c hlt2])
      (by rw [hB, hq]) (by regs_simp [h9]) (by show σ.str.size + 3 ≤ _; omega) hres hcont
    unfold InvExceptPC
    refine inv_transfer hinv hok' (by simp) (by simp [hrun]) (by simp [hsp]) ?_
      (fun i => by simp [hv]) (by regs_simp [h2]) (by regs_simp [h29])
      (fun p hp => by simp at hp) rfl rfl rfl rfl rfl
    intro r hr
    have hr' : r ∉ [Reg.x2, .x9, .x10, .x29] := by
      intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h <;> simp [h]
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState]
    exact hk3 r hr'
  · -- not a key (a sentinel's byte is `[` or `{`): `.Lfail`
    have hfail : oc_afterComma (inputOf c.input) σ = .fail := by
      by_cases hlt2 : σ.k + 1 < c.indices.size
      · rw [hpk hlt2] at hB
        simp only [oc_afterComma,
          next_some (σ := { σ with k := σ.k + 1, count := σ.count + 1 }) hlt2, hB, hq,
          beq_iff_eq, ite_false]
      · simp only [oc_afterComma,
          next_none (σ := { σ with k := σ.k + 1, count := σ.count + 1 }) hlt2]
    rw [hfail] at hres
    rw [result_fail hres]
    have hc : (BitVec.zeroExtend 32 b.toBitVec != 34#32) = true := by
      have : b.toBitVec ≠ 34#8 := by
        intro h; apply hq; exact UInt8.toBitVec_inj.mp h
      simp; bv_decide
    rw [if_pos hc]
    exact fail_exit base c entry d _ (by simp [ho2]) (by simp [hrun]) (by simp [hsp, hinv.sp])
      halign (by regs_simp [hx18]) (fun i h1 h2 => by simp [hv, hinv.vregs i h1 h2]) hinv.sized

end SimdJson.Stage2
