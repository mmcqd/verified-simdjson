import SimdJson.Proofs.Start.RootArr
import SimdJson.Proofs.Stage2ObjOpen

/-!
# Stage 2 entry: the root object (`.Lr_lc`, `OBJECT_OPEN 0`)

The code of `arr_open_object` / `ok_open_tail` with context `0`; the open scope is the root of
the chain (`st_chain_root`). The first key goes to `object_first_field_spec`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt initial)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

set_option maxHeartbeats 2000000 in
theorem st_root_object (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call)
    (entry : State) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (hwf : c.WellFormed)
    (hpc : s.pc = base + Stage2Labels.r_lc)
    (hinv0 : InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s)
    (hb0 : byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) = 0x7b)
    (hres : Result (inputOf c.input)
      (SimdJson.Model.Stage2.objectOpen (inputOf c.input) (st_σ1 (inputOf c.input)) 0) r)
    (hcont : Continues base c entry r
      (SimdJson.Model.Stage2.objectOpen (inputOf c.input) (st_σ1 (inputOf c.input)) 0)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv0
  generalize hσ : st_σ1 (inputOf c.input) = σ at *
  generalize hs0 : s.setPC (ctlPC base (inputOf c.input) .docEnd) = s0 at hinv0
  have hinv := hinv0
  have hσk : σ.k = 1 := by rw [← hσ]
  have hσt : σ.tape.size = 1 := by rw [← hσ]; rfl
  have hσc : σ.count = 0 := by rw [← hσ]; rfl
  have hσs : σ.scope = 0 := by rw [← hσ]; rfl
  have hσstr : σ.str.size = 0 := by rw [← hσ]; rfl
  have hchainO : ScopeChain (SimdJson.Model.Stage2.openScope σ 0).tape (σ.k + 1)
      (SimdJson.Model.Stage2.openScope σ 0).scope := by
    rw [hσk, ← hσ]; exact st_chain_root _ _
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
  have hstr : σ.str.size + 3 ≤ 3 * ((inputOf c.input).idx.getD (σ.k - 1) 0 + 1) := by omega
  have hm : σ.tape.size < c.tapeCap := by omega
  have hscm := hok.scope_lt
  have hcnt := hok.count_le
  have hhi : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
      (c.idx + BitVec.ofNat 64 (4 * σ.k)) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  clear hσk hσt hσc hσs hσstr
  have h2 : s.readReg64 .x2 = _ := (rr _).symm.trans hinv.x2
  have h3 : s.readReg64 .x3 = _ := (rr _).symm.trans hinv.x3
  have h4 : s.readReg64 .x4 = _ := (rr _).symm.trans hinv.x4
  have h16 : s.readReg64 .x16 = _ := (rr _).symm.trans hinv.x16
  have h29 : s.readReg64 .x29 = _ := (rr _).symm.trans hinv.x29
  have hx0 : s.readReg64 .x0 = _ := (rr _).symm.trans hinv.x0
  have hrun : s.status = .Running := by have := hinv.running; rw [← hs0] at this; simpa using this
  have hf0 := stage2_fetch base objkey_decode_0xb10
  have hf1 := stage2_fetch base objkey_decode_0xb14
  have hf2 := stage2_fetch base objkey_decode_0xb18
  have hf3 := stage2_fetch base objkey_decode_0xb1c
  have hf4 := stage2_fetch base objkey_decode_0xb20
  have hf5 := stage2_fetch base objkey_decode_0xb24
  have hf6 := stage2_fetch base objkey_decode_0xb28
  have hf7 := stage2_fetch base objkey_decode_0xb2c
  have hf8 := stage2_fetch base objkey_decode_0xb30
  have hf9 := stage2_fetch base objkey_decode_0xb34
  have hf10 := stage2_fetch base objkey_decode_0xb38
  have hf11 := stage2_fetch base objkey_decode_0xb3c
  have hf12 := stage2_fetch base objkey_decode_0xb40
  have hf13 := stage2_fetch base objkey_decode_0xb44
  have hf14 := stage2_fetch base objkey_decode_0xb48
  have hf15 := stage2_fetch base objkey_decode_0xb4c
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
  refine next_spec base c entry _ _ 0xb3c#64 σ.k (by simp) (by simp [hrun]) hf11 hf12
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
  -- the code after `NEXT` (`ok_open_tail` with context 0)
  have hroot : byte (inputOf c.input) c.indices[0] = 0x7b := by
    rw [← idx_getD_eq c hn0]; exact hb0
  have hd' : Data.WellSized c (ok_openData d σ 0) :=
    ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩
  have hfk0 := stage2_fetch base objkey_decode_0xb50
  have hfk1 := stage2_fetch base objkey_decode_0xb54
  have hfk2 := stage2_fetch base objkey_decode_0xb58
  have hx18 : s1.readReg64 .x18 = entry.readReg64 .x18 := (hk1r .x18 (by simp)).trans ((rr _).symm.trans hinv.x18)
  have hsentinel : ¬ σ.k < c.indices.size →
      byte (inputOf c.input) (idxFinal c σ.k).toNat = 0x5b ∨
      byte (inputOf c.input) (idxFinal c σ.k).toNat = 0x7b := by
    intro hlt
    have hpk : (idxFinal c σ.k).toNat = c.indices[0] := by
      rw [idxFinal_toNat c hwf σ.k hn0]
      simp only [hlt, ite_false, Array.getD, dif_pos hn0]
      rfl
    rw [hpk]; exact Or.inr hroot
  have hpk : ∀ hlt : σ.k < c.indices.size, (idxFinal c σ.k).toNat = c.indices[σ.k] := by
    intro hlt
    rw [idxFinal_toNat c hwf σ.k hn0]
    simp only [hlt, ite_true, Array.getD, dif_pos hlt]
    rfl
  have hnx : ∀ hlt : σ.k < c.indices.size,
      SimdJson.Model.Stage2.next (inputOf c.input) (SimdJson.Model.Stage2.openScope σ 0) =
      some (c.indices[σ.k], byte (inputOf c.input) c.indices[σ.k],
        { SimdJson.Model.Stage2.openScope σ 0 with k := σ.k + 1 }) :=
    fun hlt => next_some (σ := SimdJson.Model.Stage2.openScope σ 0) hlt
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  generalize hB : byte (inputOf c.input) (idxFinal c σ.k).toNat = b at *
  by_cases hq : b = 0x22
  · -- a key: `.Lobject_first_field`
    have hlt : σ.k < c.indices.size := by
      refine Classical.byContradiction fun hlt => ?_
      rcases hsentinel hlt with h | h <;> rw [hq] at h <;> exact absurd h (by decide)
    have hc : (BitVec.zeroExtend 32 b.toBitVec == 34#32) = true := by rw [hq]; decide
    rw [if_pos hc]
    rw [hpk hlt] at hB h9
    simp only [SimdJson.Model.Stage2.objectOpen, hnx hlt, hB, hq, beq_self_eq_true, ite_true]
      at hres hcont
    have hm1 := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hlt
    rw [idx_getD_eq c hlt] at hm1
    have hok' : StateOk c (inputOf c.input) .objCont
        { SimdJson.Model.Stage2.openScope σ 0 with k := σ.k + 1, count := 1 } := by
      refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
        by simp [pendingWords, SimdJson.Model.Stage2.openScope]; omega,
        by simp [SimdJson.Model.Stage2.openScope], by simp [SimdJson.Model.Stage2.openScope],
        by simp, ?_, hok.bs_le, bs_first_of hok _ (by simp) (by simp; omega),
        fun p hp => by simp at hp, fun _ => hchainO, fun _ => Or.inr hb0⟩
      simp only [pendingStrBytes, Nat.add_sub_cancel, SimdJson.Model.Stage2.openScope]
      rw [idx_getD_eq c hlt]
      omega
    refine object_first_field_spec hSlow base c entry
      { SimdJson.Model.Stage2.openScope σ 0 with k := σ.k + 1 } _ _ r c.indices[σ.k] hwf
      (by first | rfl | simp) (by simp [hrun1]) ?_
      (by show (inputOf c.input).idx.getD (σ.k + 1 - 1) 0 = _
          rw [Nat.add_sub_cancel, idx_getD_eq c hlt])
      (by rw [hB, hq])
      (by regs_simp [h9])
      (by simp only [SimdJson.Model.Stage2.openScope]; omega) hres hcont
    unfold InvExceptPC
    refine inv_open hinv hok' rfl (by simp) (by simp [hrun1]) (by simp [hsp1', rsp]) ?_
      (fun i => by simp [hv1', rv]) (by regs_simp [h2']) (by regs_simp [h41]) (by regs_simp [h161])
      (by regs_simp []) (fun p hp => by simp at hp)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a2, a4, a9, a10, a11, a12, a13, a14, a15, a16, a29⟩ := hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a29]
    rw [rr]; exact hk1r r (by simp [a2, a4, a9, a10, a12, a13, a16])
  · have hc : ¬ (BitVec.zeroExtend 32 b.toBitVec == 34#32) = true := by
      intro h; apply hq; simp only [beq_iff_eq] at h
      apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      simp at this; simpa using this
    rw [if_neg hc]
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    wp_step
    wp_step
    by_cases hc2 : b = 0x7d
    · -- `{}`: `.Lobj_close` with count 0
      have hlt : σ.k < c.indices.size := by
        refine Classical.byContradiction fun hlt => ?_
        rcases hsentinel hlt with h | h <;> rw [hc2] at h <;> exact absurd h (by decide)
      have hc' : ¬ (BitVec.zeroExtend 32 b.toBitVec != 125#32) = true := by rw [hc2]; decide
      rw [if_neg hc']
      wp_step
      rw [hpk hlt] at hB h9
      simp only [SimdJson.Model.Stage2.objectOpen, hnx hlt, hB, hq, hc2, beq_self_eq_true,
        ite_true, beq_iff_eq, ite_false] at hres hcont
      have hm1 := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hlt
      have hok' : StateOk c (inputOf c.input) .objClose
          { SimdJson.Model.Stage2.openScope σ 0 with k := σ.k + 1, count := 0 } := by
        refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
          by simp [pendingWords, SimdJson.Model.Stage2.openScope]; omega,
          by simp [SimdJson.Model.Stage2.openScope], by simp [SimdJson.Model.Stage2.openScope],
          by simp, ?_, hok.bs_le, bs_first_of hok _ (by simp) (by simp; omega),
          fun p hp => by simp at hp, fun _ => hchainO, fun _ => Or.inr hb0⟩
        simp only [pendingStrBytes, Nat.add_sub_cancel, SimdJson.Model.Stage2.openScope]
        omega
      refine hcont _ _ _ _ (Reach.here _ _) ?_
      refine inv_open hinv hok' rfl (by simp [ctlPC]) (by simp [hrun1]) (by simp [hsp1', rsp]) ?_
        (fun i => by simp [hv1', rv]) (by regs_simp [h2']) (by regs_simp [h41]) (by regs_simp [h161])
        (by regs_simp []) (fun p hp => by simp at hp)
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a2, a4, a9, a10, a11, a12, a13, a14, a15, a16, a29⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a29]
      rw [rr]; exact hk1r r (by simp [a2, a4, a9, a10, a12, a13, a16])
    · -- neither a key nor `}` (a sentinel's byte is `[` or `{`): `.Lfail`
      have hfail : SimdJson.Model.Stage2.objectOpen (inputOf c.input) σ 0 = .fail := by
        by_cases hlt : σ.k < c.indices.size
        · rw [hpk hlt] at hB
          simp only [SimdJson.Model.Stage2.objectOpen, hnx hlt, hB, hq, hc2, beq_iff_eq,
            ite_false]
        · simp only [SimdJson.Model.Stage2.objectOpen,
            next_none (σ := SimdJson.Model.Stage2.openScope σ 0) hlt]
      rw [hfail] at hres
      rw [result_fail hres]
      have hc' : (BitVec.zeroExtend 32 b.toBitVec != 125#32) = true := by
        have hne : b.toBitVec ≠ 125#8 := by
          intro h; apply hc2; exact UInt8.toBitVec_inj.mp h
        simp only [bne_iff_ne, ne_eq]; intro h; apply hne; apply BitVec.eq_of_toNat_eq
        have := congrArg BitVec.toNat h
        simp at this; simpa using this
      rw [if_pos hc']
      exact fail_exit base c entry _ _ (by simp) (by simp [hrun1]) (by simp [hsp1', ← rsp, hinv.sp])
        halign (by regs_simp [hx18]) (fun i h1 h2' => by simp [hv1', ← rv, hinv.vregs i h1 h2']) hd'

end SimdJson.Stage2
