import SimdJson.Proofs.Start.First

/-!
# Stage 2 entry: the root array (`.Lr_lb`, `ARRAY_OPEN 0`)

The code of `arr_open_array` with context `0`; the open scope is the root of the chain
(`ScopeChain.root`: slot `1`, distance `1`). Before it the machine is at `InvExceptPC … .docEnd`
for `st_σ1` (`st_inv1`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  initial)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

/-- The root container's slot is the root of the scope chain. -/
theorem st_chain_root (inp : Input) (k : Nat) :
    ScopeChain (SimdJson.Model.Stage2.openScope (st_σ1 inp) 0).tape k
      (SimdJson.Model.Stage2.openScope (st_σ1 inp) 0).scope := by
  obtain ⟨f1, f2, f3⟩ := link_fields 0 1 0 (by omega) (by omega) (by omega)
  have hg : (SimdJson.Model.Stage2.openScope (st_σ1 inp) 0).tape.getD 1 0 =
      UInt64.ofNat (0 * 2 ^ 40 + 1 * 8 + 0) := by
    simp [SimdJson.Model.Stage2.openScope, initial, Tape.maxCount]
  have hs : (SimdJson.Model.Stage2.openScope (st_σ1 inp) 0).scope = 1 := by
    simp [SimdJson.Model.Stage2.openScope, initial]
  rw [hs]
  refine .root (by omega) (by simp [SimdJson.Model.Stage2.openScope, initial]) ?_ ?_ ?_ <;> rw [hg]
  · rw [f3]
  · rw [f1]; omega
  · rw [f2]; exact Nat.le_refl 1

set_option maxHeartbeats 2000000 in
theorem st_root_array (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (hwf : c.WellFormed)
    (hpc : s.pc = base + Stage2Labels.r_lb)
    (hinv0 : InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s)
    (hb0 : byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) = 0x5b)
    (hres : Result (inputOf c.input)
      (SimdJson.Model.Stage2.arrayOpen (inputOf c.input) (st_σ1 (inputOf c.input)) 0) r)
    (hcont : Continues base c entry r
      (SimdJson.Model.Stage2.arrayOpen (inputOf c.input) (st_σ1 (inputOf c.input)) 0)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv0
  generalize hσ : st_σ1 (inputOf c.input) = σ at *
  generalize hs0 : s.setPC (ctlPC base (inputOf c.input) .docEnd) = s0 at hinv0
  have hinv := hinv0
  have hσk : σ.k = 1 := by rw [← hσ]
  have hσt : σ.tape.size = 1 := by rw [← hσ]; rfl
  have hσc : σ.count = 0 := by rw [← hσ]; rfl
  have hσs : σ.scope = 0 := by rw [← hσ]; rfl
  have rr : ∀ r : Reg, s0.readReg64 r = s.readReg64 r := fun r => by rw [← hs0]; simp
  have rv : ∀ i, s0.readVReg128 i = s.readVReg128 i := fun i => by rw [← hs0]; simp
  have rsp : s0.sp = s.sp := by rw [← hs0]; simp
  have halign := hinv.sp_aligned
  have hnowrap := hwf.idx_no_wrap
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hcap := hwf.tape_has_room
  have hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1 := by omega
  have hm : σ.tape.size < c.tapeCap := by omega
  have hscm := hok.scope_lt
  have hcnt := hok.count_le
  have hchainO : ScopeChain (SimdJson.Model.Stage2.openScope σ 0).tape (σ.k + 1)
      (SimdJson.Model.Stage2.openScope σ 0).scope := by
    rw [hσk, ← hσ]; exact st_chain_root _ _
  have hhi : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
      (c.idx + BitVec.ofNat 64 (4 * σ.k)) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 : s.readReg64 .x2 = _ := (rr _).symm.trans hinv.x2
  have h3 : s.readReg64 .x3 = _ := (rr _).symm.trans hinv.x3
  have h4 : s.readReg64 .x4 = _ := (rr _).symm.trans hinv.x4
  have h16 : s.readReg64 .x16 = _ := (rr _).symm.trans hinv.x16
  have h29 : s.readReg64 .x29 = _ := (rr _).symm.trans hinv.x29
  have hx0 : s.readReg64 .x0 = _ := (rr _).symm.trans hinv.x0
  have hx7 : s.readReg64 .x7 = _ := (rr _).symm.trans hinv.x7
  have hx18 : s.readReg64 .x18 = _ := (rr _).symm.trans hinv.x18
  have hsp : s.sp = _ := rsp.symm.trans hinv.sp
  have hrun : s.status = .Running := by have := hinv.running; rw [← hs0] at this; simpa using this
  have hf0 := stage2_fetch base st_decode_0x1f8
  have hf1 := stage2_fetch base st_decode_0x1fc
  have hf2 := stage2_fetch base st_decode_0x200
  have hf3 := stage2_fetch base st_decode_0x204
  have hf4 := stage2_fetch base st_decode_0x208
  have hf5 := stage2_fetch base st_decode_0x20c
  have hf6 := stage2_fetch base st_decode_0x210
  have hf7 := stage2_fetch base st_decode_0x214
  have hf8 := stage2_fetch base st_decode_0x218
  have hf9 := stage2_fetch base st_decode_0x21c
  have hf10 := stage2_fetch base st_decode_0x220
  have hf11 := stage2_fetch base st_decode_0x224
  have hf12 := stage2_fetch base st_decode_0x228
  have hf13 := stage2_fetch base st_decode_0x22c
  have hf14 := stage2_fetch base st_decode_0x230
  have hf15 := stage2_fetch base st_decode_0x234
  have hf16 := stage2_fetch base st_decode_0x238
  have hf17 := stage2_fetch base st_decode_0x23c
  have hf18 := stage2_fetch base st_decode_0x240
  clear hσk hσt hσc hσs
  unfold Run
  rw [live_tape1_split base c entry d σ.tape.size hm]
  sym_block
  have hlw := link_word c.tape σ.tape.size σ.scope σ.count 0 0#64 rfl (by omega) hscm (by omega)
    (by omega)
  rw [BitVec.add_zero] at hlw
  rw [hlw]
  rw [live_tape1_join base c entry d σ.tape.size hm]
  have hp : (idxFinal c σ.k).toNat < c.input.size := by
    rw [idxFinal_toNat c hwf σ.k hn0]
    have hlt := (index_facts c.input).2
    split
    · rename_i h; exact hlt _ h
    · exact hlt 0 hn0
  refine next_spec base c entry _ _ 0x224#64 σ.k (by simp) (by simp [hrun]) hf11 hf12
    (by regs_simp [h2]) (by omega) (by regs_simp [hx0]) hp ?_
  intro s1 hpc1 hkeep1 h2' h9 h10
  obtain ⟨hrun1, hsp1, hr1, hv1⟩ := hkeep1
  simp only [BitVec.reduceAdd] at hpc1
  have hk1r : ∀ r : Reg, r ∉ [Reg.x2, .x4, .x9, .x10, .x12, .x13, .x16] →
      s1.readReg64 r = s.readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a2, a4, a9, a10, a12, a13, a16⟩ := hr
    rw [hr1 r (by simp [a2, a9, a10])]
    simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a16]
  have h41 : s1.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)) := by
    rw [hr1 .x4 (by simp)]; regs_simp []
    exact tape_next _ _
  have h161 : s1.readReg64 .x16 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    rw [hr1 .x16 (by simp)]; regs_simp []
  have hsp1' : s1.sp = s.sp := by rw [hsp1]; simp
  have hv1' : ∀ i, s1.readVReg128 i = s.readVReg128 i := by intro i; rw [hv1]; simp
  have hrun1' := hrun1
  clear hr1 hsp1 hv1
  by_cases hlt : σ.k < c.indices.size
  · have hpk : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
      rw [idxFinal_toNat c hwf σ.k hn0]
      simp only [hlt, ite_true, Array.getD, dif_pos hlt]
      rfl
    rw [hpk] at h9 h10
    have hnx : SimdJson.Model.Stage2.next (inputOf c.input) (SimdJson.Model.Stage2.openScope σ 0) =
        some (c.indices[σ.k], byte (inputOf c.input) c.indices[σ.k],
          { SimdJson.Model.Stage2.openScope σ 0 with k := σ.k + 1 }) :=
      next_some (σ := SimdJson.Model.Stage2.openScope σ 0) hlt
    simp only [SimdJson.Model.Stage2.arrayOpen, hnx] at hres hcont
    have hstr := hok.str_room
    simp only [pendingStrBytes] at hstr
    by_cases hb : byte (inputOf c.input) c.indices[σ.k] = 0x5d
    · -- `[]`: straight to `.Larr_close` with count 0
      simp only [hb, beq_self_eq_true, ite_true] at hres hcont
      rw [hb] at h10
      have hfa := stage2_fetch base stage2_decode_0xa24
      sym_block
      have hok' : StateOk c (inputOf c.input) .arrClose
          { SimdJson.Model.Stage2.openScope σ 0 with k := σ.k + 1, count := 0 } := by
        have hm1 := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hlt
        refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
          by simp [pendingWords, SimdJson.Model.Stage2.openScope]; omega,
          by simp [SimdJson.Model.Stage2.openScope], by simp [SimdJson.Model.Stage2.openScope],
          by simp, ?_, hok.bs_le, bs_first_of hok _ (by simp) (by simp; omega),
          fun p hp => by simp at hp, fun _ => hchainO, fun _ => Or.inl hb0⟩
        simp only [pendingStrBytes, Nat.add_sub_cancel, SimdJson.Model.Stage2.openScope]
        omega
      refine hcont _ _ _ _ (Reach.here _ _) ?_
      refine inv_open hinv hok' rfl (by simp [ctlPC]) (by simp [hrun1']) (by simp [hsp1', rsp])
        ?_ (fun i => by simp [hv1', rv]) (by regs_simp [h2']) (by regs_simp [h41]) (by regs_simp [h161])
        (by regs_simp []) (fun p hp => by simp at hp)
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a2, a4, a9, a10, a11, a12, a13, a14, a15, a16, a29⟩ := hr
      simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
        Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a29]
      rw [rr]; exact hk1r r (by simp [a2, a4, a9, a10, a12, a13, a16])
    · -- a first element
      simp only [hb, beq_iff_eq, ite_false] at hres hcont
      have hw : (byte (inputOf c.input) c.indices[σ.k]).toBitVec ≠ 93#8 := by
        intro h; apply hb; exact UInt8.toBitVec_inj.mp h
      sym_block
      wp_step
      have hc : ¬ ((BitVec.zeroExtend 32 (byte (inputOf c.input) c.indices[σ.k]).toBitVec ==
          93#32) = true) := by simp; bv_decide
      rw [if_neg hc]
      sym_block
      refine dispatch_arr_spec base c entry _ _ 0x238#64 (byte (inputOf c.input) c.indices[σ.k]).toBitVec (by simp) (by simp [hrun1']) hf16 hf17
        hf18 (by regs_simp [hk1r .x7 (by simp), hx7]) (by regs_simp [h10])
        (by simp [hsp1', hsp]) halign ?_
      intro s2 hpc2 hkeep2
      obtain ⟨hrun2, hsp2, hr2, hv2⟩ := hkeep2
      have hok' : StateOk c (inputOf c.input) (.arrValue c.indices[σ.k])
          { SimdJson.Model.Stage2.openScope σ 0 with k := σ.k + 1, count := 1 } := by
        have hm1 := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hlt
        refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
          by simp [pendingWords, SimdJson.Model.Stage2.openScope]; omega,
          by simp [SimdJson.Model.Stage2.openScope], by simp [SimdJson.Model.Stage2.openScope],
          by simp, ?_, hok.bs_le, bs_first_of hok _ (by simp) (by simp; omega),
          fun p hp => by
            simp only [Ctl.arrValue.injEq, reduceCtorEq, or_false] at hp
            subst hp; show (inputOf c.input).idx.getD (σ.k + 1 - 1) 0 = _
            rw [Nat.add_sub_cancel, idx_getD_eq c hlt],
          fun _ => hchainO, fun _ => Or.inl hb0⟩
        simp only [pendingStrBytes, Nat.add_sub_cancel, SimdJson.Model.Stage2.openScope]
        omega
      refine hcont _ _ _ _ (Reach.here _ _) ?_
      refine inv_open hinv hok' rfl (by rw [hpc2]; simp [ctlPC, classAt]) hrun2
        (by rw [hsp2]; simp [hsp1', rsp]) ?_ (fun i => by rw [hv2]; simp [hv1', rv])
        (by rw [hr2 .x2 (by simp)]; regs_simp [h2']) (by rw [hr2 .x4 (by simp)]; regs_simp [h41])
        (by rw [hr2 .x16 (by simp)]; regs_simp [h161]) (by rw [hr2 .x29 (by simp)]; regs_simp []) ?_
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨a2, a4, a9, a10, a11, a12, a13, a14, a15, a16, a29⟩ := hr
        rw [hr2 r (by simp [a11, a12])]
        simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
          Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a29]
        rw [rr]; exact hk1r r (by simp [a2, a4, a9, a10, a12, a13, a16])
      · intro p hp
        simp only [Ctl.arrValue.injEq, reduceCtorEq, or_false] at hp
        subst hp
        exact ⟨by rw [hr2 .x9 (by simp)]; regs_simp [h9], by rw [hr2 .x10 (by simp)]; regs_simp [h10]⟩
  · -- the indices are exhausted: the sentinel `[` / `{` is dispatched to an opener that rejects it
    have hkn' : σ.k = c.indices.size := by omega
    have hnx : SimdJson.Model.Stage2.next (inputOf c.input) (SimdJson.Model.Stage2.openScope σ 0) =
        none := next_none (σ := SimdJson.Model.Stage2.openScope σ 0) hlt
    simp only [SimdJson.Model.Stage2.arrayOpen, hnx] at hres
    rw [result_fail hres]
    have hpk : (idxFinal c σ.k).toNat = c.indices[0] := by
      rw [idxFinal_toNat c hwf σ.k hn0]
      simp only [hlt, ite_false, Array.getD, dif_pos hn0]
      rfl
    rw [hpk] at h10
    have hroot : byte (inputOf c.input) c.indices[0] = 0x5b := by
      rw [← idx_getD_eq c hn0]; exact hb0
    have hx2' : s1.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (c.indices.size + 1)) := by
      rw [h2', hkn']
    have hx3' : s1.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size) := by
      rw [hk1r .x3 (by simp)]; exact h3
    have hhi2 : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
        (c.idx + BitVec.ofNat 64 (4 * (c.indices.size + 1))) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    clear h9 h2' h2 h3 hhi
    have hf0' := stage2_fetch base stage2_decode_0x160
    have hf1' := stage2_fetch base stage2_decode_0x164
    have hfa0 := stage2_fetch base stage2_decode_0xa90
    have hfa1 := stage2_fetch base stage2_decode_0xa94
    have hb0 := hroot
    all_goals
      rw [hb0] at h10
      sym_block
      refine dispatch_arr_spec base c entry _ _ 0x238#64 (byte (inputOf c.input) c.indices[0]).toBitVec
        (by simp) (by simp [hrun1']) hf16 hf17 hf18 (by regs_simp [hk1r .x7 (by simp), hx7])
        (by regs_simp [h10, hb0]) (by simp [hsp1', hsp]) halign ?_
      intro s2 hpc2 hkeep2
      obtain ⟨hrun2, hsp2, hr2, hv2⟩ := hkeep2
      have h42 : s2.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (c.indices.size + 1)) := by
        rw [hr2 .x2 (by simp)]; regs_simp [hx2']
      have h43 : s2.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size) := by
        rw [hr2 .x3 (by simp)]; regs_simp [hx3']
      rw [hb0] at hpc2
      simp [arrHandler, Stage2Tables.valueClass] at hpc2
      sym_block
      exact fail_exit base c entry _ _ (by simp) (by simp [hrun2])
        (by simp [hsp2, hsp1', hsp]) halign
        (by simp; rw [hr2 .x18 (by simp)]; regs_simp [hk1r .x18 (by simp)]; exact hx18)
        (fun i h1 h2 => by simp [hv2, hv1', ← rv, hinv.vregs i h1 h2])
        ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩



end SimdJson.Stage2
