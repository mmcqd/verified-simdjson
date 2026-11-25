import SimdJson.Proofs.ObjKey.First

/-!
# Stage 2: opening an object inside a container

`OBJECT_OPEN ctx` (`.La_lc`, `.Lo_lc`): `cmp x2, x3; b.hi .Lfail`, the back-link word, `NEXT`,
then `"` → `.Lobject_first_field` (`object_first_field_spec`), else `.Lobj_first_not_key`:
`}` → `mov x29, #0` → `.Lobj_close`, else `.Lfail`. The model's step is `objectOpen`. The
link word, scope chain and `StateOk` reasoning are those of `arr_open_array`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

theorem ok_value_obj (inp : Input) (σ : S) (p ctx : Nat) (cont : Ctl)
    (h : Stage2Tables.valueClass (byte inp p).toNat = 7) :
    SimdJson.Model.Stage2.value inp σ p ctx cont = SimdJson.Model.Stage2.objectOpen inp σ ctx := by
  simp [SimdJson.Model.Stage2.value, h]

/-- The memory contents after `OBJECT_OPEN ctx` wrote the back-link word. -/
abbrev ok_openData (d : Data) (σ : S) (ctx : Nat) : Data :=
  { d with tape := (u64Set d.tape σ.tape.size
    (BitVec.ofNat 64 (min σ.count Tape.maxCount * 2 ^ 40 + (σ.tape.size - σ.scope) * 8 + ctx))) }

set_option maxHeartbeats 1000000 in
/-- **`OBJECT_OPEN` after its `NEXT`** (site-generic: the site `base + a`, the `cmp w10, #0x22;
    b.eq .Lobject_first_field; b .Lobj_first_not_key` at `a + 52 … a + 60`), from the state `s1`
    the link word and `NEXT` leave (as in `arr_open_array`), for a container value at `ctl`. -/
theorem ok_open_tail (hSlow : StringSlowStatement) {base : BitVec 64} {c : Call} {entry : State}
    {ctl : Ctl} {σ : S} {d : Data} {s s1 : State} {r : Option (Array UInt64 × Array UInt8)}
    {p0 : Nat} (ctx : Nat) (hctx : ctx = 1 ∨ ctx = 2) (a o1 o2 : BitVec 64) (hwf : c.WellFormed)
    (hinv : Inv base c entry ctl σ d s) (hctl : ctl = .arrValue p0 ∨ ctl = .objValue p0)
    (hf0 : (machineCode base).fetch (base + (a + 52#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 34#12 false))
    (hf1 : (machineCode base).fetch (base + (a + 56#64)) = some (.bCond .EQ o1))
    (hf2 : (machineCode base).fetch (base + (a + 60#64)) = some (.b o2))
    (ho1 : base + (a + 56#64) + o1 = base + Stage2Labels.object_first_field)
    (ho2 : base + (a + 60#64) + o2 = base + 0xb50#64)
    (hpc1 : s1.pc = base + (a + 52#64)) (hrun1 : s1.status = .Running) (hsp1 : s1.sp = s.sp)
    (hv1 : ∀ i, s1.readVReg128 i = s.readVReg128 i)
    (hk1r : ∀ r : Reg, r ∉ [Reg.x2, .x4, .x9, .x10, .x12, .x13, .x16] →
      s1.readReg64 r = s.readReg64 r)
    (h2 : s1.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)))
    (h4 : s1.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)))
    (h16 : s1.readReg64 .x16 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size))
    (h9 : s1.readReg64 .x9 = BitVec.ofNat 64 (idxFinal c σ.k).toNat)
    (h10 : s1.readReg64 .x10 =
      (byte (inputOf c.input) (idxFinal c σ.k).toNat).toBitVec.zeroExtend 64)
    (hres : Result (inputOf c.input) (SimdJson.Model.Stage2.objectOpen (inputOf c.input) σ ctx) r)
    (hcont : Continues base c entry r (SimdJson.Model.Stage2.objectOpen (inputOf c.input) σ ctx)) :
    SepWP (machineCode base) (returnAddress entry) s1
      (LiveMemory base c entry (ok_openData d σ ctx))
      (FinalPost c entry r) := by
  have hok := hinv.ok
  have halign := hinv.sp_aligned
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hroom := hok.tape_room
  have hstr := hok.str_room
  have hpw : pendingWords ctl = 2 := by rcases hctl with h | h <;> subst h <;> rfl
  have hps : pendingStrBytes ctl = 3 := by rcases hctl with h | h <;> subst h <;> rfl
  have hnd : ctl ≠ .docEnd := by rcases hctl with h | h <;> subst h <;> simp
  rw [hpw] at hroom
  rw [hps] at hstr
  have hcnt := hok.count_le
  have hchainO : ScopeChain (SimdJson.Model.Stage2.openScope σ ctx).tape (σ.k + 1)
      (SimdJson.Model.Stage2.openScope σ ctx).scope :=
    (hok.chain hnd).openScope σ.count ctx hctx (by omega) (by omega) (by omega)
  have hroot := hok.root_open hnd
  rw [idx_getD_eq c hn0] at hroot
  have hd' : Data.WellSized c (ok_openData d σ ctx) :=
    ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩
  have hfk0 := stage2_fetch base objkey_decode_0xb50
  have hfk1 := stage2_fetch base objkey_decode_0xb54
  have hfk2 := stage2_fetch base objkey_decode_0xb58
  have hx18 : s1.readReg64 .x18 = entry.readReg64 .x18 := (hk1r .x18 (by simp)).trans hinv.x18
  have hsentinel : ¬ σ.k < c.indices.size →
      byte (inputOf c.input) (idxFinal c σ.k).toNat = 0x5b ∨
      byte (inputOf c.input) (idxFinal c σ.k).toNat = 0x7b := by
    intro hlt
    have hpk : (idxFinal c σ.k).toNat = c.indices[0] := by
      rw [idxFinal_toNat c hwf σ.k hn0]
      simp only [hlt, ite_false, Array.getD, dif_pos hn0]
      rfl
    rw [hpk]; exact hroot
  have hpk : ∀ hlt : σ.k < c.indices.size, (idxFinal c σ.k).toNat = c.indices[σ.k] := by
    intro hlt
    rw [idxFinal_toNat c hwf σ.k hn0]
    simp only [hlt, ite_true, Array.getD, dif_pos hlt]
    rfl
  have hnx : ∀ hlt : σ.k < c.indices.size,
      SimdJson.Model.Stage2.next (inputOf c.input) (SimdJson.Model.Stage2.openScope σ ctx) =
      some (c.indices[σ.k], byte (inputOf c.input) c.indices[σ.k],
        { SimdJson.Model.Stage2.openScope σ ctx with k := σ.k + 1 }) :=
    fun hlt => next_some (σ := SimdJson.Model.Stage2.openScope σ ctx) hlt
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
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
        { SimdJson.Model.Stage2.openScope σ ctx with k := σ.k + 1, count := 1 } := by
      refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
        by simp [pendingWords, SimdJson.Model.Stage2.openScope]; omega,
        by simp [SimdJson.Model.Stage2.openScope], by simp [SimdJson.Model.Stage2.openScope],
        by simp, ?_, hok.bs_le, bs_first_of hok _ (by simp) (by simp; omega),
        fun p hp => by simp at hp, fun _ => hchainO, fun _ => hok.root_open hnd⟩
      simp only [pendingStrBytes, Nat.add_sub_cancel, SimdJson.Model.Stage2.openScope]
      rw [idx_getD_eq c hlt]
      omega
    refine object_first_field_spec hSlow base c entry
      { SimdJson.Model.Stage2.openScope σ ctx with k := σ.k + 1 } _ _ r c.indices[σ.k] hwf
      (by simp [ho1]) (by simp [hrun1]) ?_
      (by show (inputOf c.input).idx.getD (σ.k + 1 - 1) 0 = _
          rw [Nat.add_sub_cancel, idx_getD_eq c hlt])
      (by rw [hB, hq])
      (by regs_simp [h9])
      (by simp only [SimdJson.Model.Stage2.openScope]; omega) hres hcont
    unfold InvExceptPC
    refine inv_open hinv hok' rfl (by simp) (by simp [hrun1]) (by simp [hsp1]) ?_
      (fun i => by simp [hv1]) (by regs_simp [h2]) (by regs_simp [h4]) (by regs_simp [h16])
      (by regs_simp []) (fun p hp => by simp at hp)
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a2, a4, a9, a10, a11, a12, a13, a14, a15, a16, a29⟩ := hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a29]
    exact hk1r r (by simp [a2, a4, a9, a10, a12, a13, a16])
  · have hc : ¬ (BitVec.zeroExtend 32 b.toBitVec == 34#32) = true := by
      intro h; apply hq
      apply UInt8.toBitVec_inj.mp
      simp at h; bv_decide
    rw [if_neg hc]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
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
          { SimdJson.Model.Stage2.openScope σ ctx with k := σ.k + 1, count := 0 } := by
        refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
          by simp [pendingWords, SimdJson.Model.Stage2.openScope]; omega,
          by simp [SimdJson.Model.Stage2.openScope], by simp [SimdJson.Model.Stage2.openScope],
          by simp, ?_, hok.bs_le, bs_first_of hok _ (by simp) (by simp; omega),
          fun p hp => by simp at hp, fun _ => hchainO, fun _ => hok.root_open hnd⟩
        simp only [pendingStrBytes, Nat.add_sub_cancel, SimdJson.Model.Stage2.openScope]
        omega
      refine hcont _ _ _ _ (Reach.here _ _) ?_
      refine inv_open hinv hok' rfl (by simp [ctlPC]) (by simp [hrun1]) (by simp [hsp1]) ?_
        (fun i => by simp [hv1]) (by regs_simp [h2]) (by regs_simp [h4]) (by regs_simp [h16])
        (by regs_simp []) (fun p hp => by simp at hp)
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a2, a4, a9, a10, a11, a12, a13, a14, a15, a16, a29⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a29]
      exact hk1r r (by simp [a2, a4, a9, a10, a12, a13, a16])
    · -- neither a key nor `}` (a sentinel's byte is `[` or `{`): `.Lfail`
      have hfail : SimdJson.Model.Stage2.objectOpen (inputOf c.input) σ ctx = .fail := by
        by_cases hlt : σ.k < c.indices.size
        · rw [hpk hlt] at hB
          simp only [SimdJson.Model.Stage2.objectOpen, hnx hlt, hB, hq, hc2, beq_iff_eq,
            ite_false]
        · simp only [SimdJson.Model.Stage2.objectOpen,
            next_none (σ := SimdJson.Model.Stage2.openScope σ ctx) hlt]
      rw [hfail] at hres
      rw [result_fail hres]
      have hc' : (BitVec.zeroExtend 32 b.toBitVec != 125#32) = true := by
        have : b.toBitVec ≠ 125#8 := by
          intro h; apply hc2; exact UInt8.toBitVec_inj.mp h
        simp; bv_decide
      rw [if_pos hc']
      exact fail_exit base c entry _ _ (by simp) (by simp [hrun1]) (by simp [hsp1, hinv.sp])
        halign (by regs_simp [hx18]) (fun i h1 h2 => by simp [hv1, hinv.vregs i h1 h2]) hd'

set_option maxHeartbeats 2000000 in
/-- **`.La_lc`** (`OBJECT_OPEN 1`): an object as an array element. -/
theorem arr_open_object (hSlow : StringSlowStatement) : ArrOpenObjectStatement := by
  intro base c entry ctl σ d s r hwf happ hinv hres hcont
  cases ctl with
  | arrValue p0 => ?_
  | _ => simp [arrValueOf] at happ
  simp only [arrValueOf, List.mem_singleton] at happ
  have hnowrap := hwf.idx_no_wrap
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hroom := hok.tape_room
  have hcap := hwf.tape_has_room
  simp only [pendingWords] at hroom
  have hm : σ.tape.size < c.tapeCap := by omega
  have hscm := hok.scope_lt
  have hcnt := hok.count_le
  have hstep : step (inputOf c.input) (.arrValue p0) σ =
      SimdJson.Model.Stage2.objectOpen (inputOf c.input) σ 1 := ok_value_obj _ _ _ _ _ happ
  rw [hstep] at hres hcont
  have hpc : s.pc = base + 0xa90#64 := by
    rw [hinv.pc]; simp only [ctlPC, arrHandler, classAt] at happ ⊢; simp [happ]
  have hhi : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
      (c.idx + BitVec.ofNat 64 (4 * σ.k)) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 := hinv.x2
  have h3 := hinv.x3
  have h4 := hinv.x4
  have h16 := hinv.x16
  have h29 := hinv.x29
  have hrun := hinv.running
  have hf0 := stage2_fetch base objkey_decode_0xa90
  have hf1 := stage2_fetch base objkey_decode_0xa94
  have hf2 := stage2_fetch base objkey_decode_0xa98
  have hf3 := stage2_fetch base objkey_decode_0xa9c
  have hf4 := stage2_fetch base objkey_decode_0xaa0
  have hf5 := stage2_fetch base objkey_decode_0xaa4
  have hf6 := stage2_fetch base objkey_decode_0xaa8
  have hf7 := stage2_fetch base objkey_decode_0xaac
  have hf8 := stage2_fetch base objkey_decode_0xab0
  have hf9 := stage2_fetch base objkey_decode_0xab4
  have hf10 := stage2_fetch base objkey_decode_0xab8
  have hf11 := stage2_fetch base objkey_decode_0xabc
  have hf12 := stage2_fetch base objkey_decode_0xac0
  have hf13 := stage2_fetch base objkey_decode_0xac4
  have hf14 := stage2_fetch base objkey_decode_0xac8
  have hf15 := stage2_fetch base objkey_decode_0xacc
  unfold Run
  rw [live_tape1_split base c entry d σ.tape.size hm]
  sym_block
  rw [link_word c.tape σ.tape.size σ.scope σ.count 1 1#64 rfl (by omega) hscm (by omega) (by omega)]
  rw [live_tape1_join base c entry d σ.tape.size hm]
  have hp : (idxFinal c σ.k).toNat < c.input.size := by
    rw [idxFinal_toNat c hwf σ.k hn0]
    have hlt := (index_facts c.input).2
    split
    · rename_i h; exact hlt _ h
    · exact hlt 0 hn0
  refine next_spec base c entry _ _ 0xabc#64 σ.k (by simp) (by simp [hrun]) hf11 hf12
    (by regs_simp [h2]) (by omega) (by regs_simp [hinv.x0]) hp ?_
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
  exact ok_open_tail hSlow 1 (Or.inl rfl) 0xa90#64 216#64 132#64 hwf hinv (Or.inl rfl) hf13 hf14 hf15
    (by bv_omega) (by bv_omega) (by simp only [hpc1, BitVec.reduceAdd]) hrun1 hsp1' hv1' hk1r
    h2' h41 h161 h9 h10 hres hcont

set_option maxHeartbeats 2000000 in
/-- **`.Lo_lc`** (`OBJECT_OPEN 2`): an object as a member value. -/
theorem obj_open_object (hSlow : StringSlowStatement) : ObjOpenObjectStatement := by
  intro base c entry ctl σ d s r hwf happ hinv hres hcont
  cases ctl with
  | objValue p0 => ?_
  | _ => simp [objValueOf] at happ
  simp only [objValueOf, List.mem_singleton] at happ
  have hnowrap := hwf.idx_no_wrap
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hroom := hok.tape_room
  have hcap := hwf.tape_has_room
  simp only [pendingWords] at hroom
  have hm : σ.tape.size < c.tapeCap := by omega
  have hscm := hok.scope_lt
  have hcnt := hok.count_le
  have hstep : step (inputOf c.input) (.objValue p0) σ =
      SimdJson.Model.Stage2.objectOpen (inputOf c.input) σ 2 := ok_value_obj _ _ _ _ _ happ
  rw [hstep] at hres hcont
  have hpc : s.pc = base + 0xad0#64 := by
    rw [hinv.pc]; simp only [ctlPC, objHandler, classAt] at happ ⊢; simp [happ]
  have hhi : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
      (c.idx + BitVec.ofNat 64 (4 * σ.k)) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have h2 := hinv.x2
  have h3 := hinv.x3
  have h4 := hinv.x4
  have h16 := hinv.x16
  have h29 := hinv.x29
  have hrun := hinv.running
  have hf0 := stage2_fetch base objkey_decode_0xad0
  have hf1 := stage2_fetch base objkey_decode_0xad4
  have hf2 := stage2_fetch base objkey_decode_0xad8
  have hf3 := stage2_fetch base objkey_decode_0xadc
  have hf4 := stage2_fetch base objkey_decode_0xae0
  have hf5 := stage2_fetch base objkey_decode_0xae4
  have hf6 := stage2_fetch base objkey_decode_0xae8
  have hf7 := stage2_fetch base objkey_decode_0xaec
  have hf8 := stage2_fetch base objkey_decode_0xaf0
  have hf9 := stage2_fetch base objkey_decode_0xaf4
  have hf10 := stage2_fetch base objkey_decode_0xaf8
  have hf11 := stage2_fetch base objkey_decode_0xafc
  have hf12 := stage2_fetch base objkey_decode_0xb00
  have hf13 := stage2_fetch base objkey_decode_0xb04
  have hf14 := stage2_fetch base objkey_decode_0xb08
  have hf15 := stage2_fetch base objkey_decode_0xb0c
  unfold Run
  rw [live_tape1_split base c entry d σ.tape.size hm]
  sym_block
  rw [link_word c.tape σ.tape.size σ.scope σ.count 2 2#64 rfl (by omega) hscm (by omega) (by omega)]
  rw [live_tape1_join base c entry d σ.tape.size hm]
  have hp : (idxFinal c σ.k).toNat < c.input.size := by
    rw [idxFinal_toNat c hwf σ.k hn0]
    have hlt := (index_facts c.input).2
    split
    · rename_i h; exact hlt _ h
    · exact hlt 0 hn0
  refine next_spec base c entry _ _ 0xafc#64 σ.k (by simp) (by simp [hrun]) hf11 hf12
    (by regs_simp [h2]) (by omega) (by regs_simp [hinv.x0]) hp ?_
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
  exact ok_open_tail hSlow 2 (Or.inr rfl) 0xad0#64 152#64 68#64 hwf hinv (Or.inr rfl) hf13 hf14 hf15
    (by bv_omega) (by bv_omega) (by simp only [hpc1, BitVec.reduceAdd]) hrun1 hsp1' hv1' hk1r
    h2' h41 h161 h9 h10 hres hcont

end SimdJson.Stage2
