import SimdJson.Proofs.Stage2StrHandlers
import SimdJson.Proofs.Stage2StrInline

/-!
# Stage 2: strings in arrays

* `arr_cont_at`: the fused `ARR_CONT` after the inline string copy at `.La_str`
  (`0x2a0 … 0x2cc`: `NEXT; cmp w10, #','; b.ne .Larr_not_comma; add x29, x29, #1; NEXT;
  cmp w10, #'"'; b.eq .La_str; DISPATCH_ARR`), from `InvExceptPC … .arrCont σ`;
* `arr_string : StringSlowStatement → ArrStringStatement`: `.La_str` (`STRING .La_str_slow`,
  then the fused tail), and its slow label (`bl .Lstring_slow; b .Larray_continue`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-! `Stage2ArrLit` cannot be imported next to `Stage2StrInline` (both declare `load_input64_str`),
so its sentinel lemma is repeated here. -/

/-- A sentinel dispatched as an array element (`[` or `{`) fails at the open's first check
    (`cmp x2, x3; b.hi .Lfail`). (= `sentinel_open_fail` of `Stage2ArrLit`.) -/
theorem sentinel_open_fail' (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (b : UInt8) (m : Nat) (hwf : c.WellFormed)
    (hb : b = 0x5b ∨ b = 0x7b)
    (hpc : s.pc = base + arrHandler (Stage2Tables.valueClass b.toNat)) (hrun : s.status = .Running)
    (hsp : s.sp = entry.sp - 432#64) (halign : entry.sp &&& 0xf#64 = 0#64)
    (h18 : s.readReg64 .x18 = entry.readReg64 .x18)
    (hv : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → s.readVReg128 i = entry.readVReg128 i)
    (hd : d.WellSized c)
    (h2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * m))
    (h3 : s.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size))
    (hm : c.indices.size < m) (hm8 : m ≤ c.indices.size + 8) :
    Run base c entry none s (LiveMemory base c entry d) := by
  have hnowrap := hwf.idx_no_wrap
  have hhi : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
      (c.idx + BitVec.ofNat 64 (4 * m)) = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  unfold Run
  rcases hb with hb0 | hb0
  · have hf0' := stage2_fetch base stage2_decode_0x160
    have hf1' := stage2_fetch base stage2_decode_0x164
    rw [hb0] at hpc
    simp [arrHandler, Stage2Tables.valueClass] at hpc
    sym_block
    exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp])
      halign (by simp [h18]) (fun i h1 h2 => by simp [hv i h1 h2]) hd
  · have hf0' := stage2_fetch base stage2_decode_0xa90
    have hf1' := stage2_fetch base stage2_decode_0xa94
    rw [hb0] at hpc
    simp [arrHandler, Stage2Tables.valueClass] at hpc
    sym_block
    exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp])
      halign (by simp [h18]) (fun i h1 h2 => by simp [hv i h1 h2]) hd

/-- Evaluate `readReg64` of a state built by `writeReg64` / `setPC` at concrete registers. -/
local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*])

/-- Value class `2` is exactly the byte `"`. -/
theorem valueClass_two (b : UInt8) (h : Stage2Tables.valueClass b.toNat = 2) : b = 0x22 := by
  unfold Stage2Tables.valueClass at h
  by_cases h1 : 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39
  · rw [if_pos h1] at h; exact absurd h (by decide)
  rw [if_neg h1] at h
  by_cases h2 : b.toNat = 0x22
  · apply UInt8.toNat_inj.mp; rw [h2]; rfl
  rw [if_neg h2] at h
  repeat' (split at h)
  all_goals exact absurd h (by decide)

/-- **From a string value in an array to the string's continuation**: once the routing prefix of
    `STRING` has run (writing only `x2, x11, x12, x15`), the state with `x2` put back is at
    `.arrCont` for the same model state, except for the program counter. -/
theorem inv_arr_start {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s s' : State} {p : Nat} (hinv : Inv base c entry (.arrValue p) σ d s)
    (hk : Keeps [.x2, .x11, .x12, .x15] s s') :
    InvExceptPC base c entry .arrCont σ d (s'.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))) := by
  obtain ⟨hrun, hsp, hr, hv⟩ := hk
  have hok := hinv.ok
  have hok' : StateOk c (inputOf c.input) .arrCont σ := by
    have hroom := hok.tape_room
    have hstr := hok.str_room
    simp only [pendingWords, pendingStrBytes] at hroom hstr
    exact ⟨hok.k_pos, hok.k_le, by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
      hok.count_le, by show σ.str.size + pendingStrBytes .arrCont ≤ _; simp only [pendingStrBytes]; omega, hok.bs_le, hok.bs_first,
      fun p hp => by simp at hp, fun _ => hok.chain (by simp), fun _ => hok.root_open (by simp)⟩
  unfold InvExceptPC
  refine inv_transfer hinv hok' (by simp) (by simp [hrun]) (by simp [hsp]) ?_ (fun i => by simp [hv])
    (by regs_simp []) ?_ (fun p hp => by simp at hp) rfl rfl rfl rfl rfl
  · intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨a2, a9, a10, a11, a12, a13, a14, a15, a29⟩ := hr'
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a2]
    exact hr r (by simp [a2, a11, a12, a15])
  · simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ (by decide : Reg.x29 ≠ Reg.x2)]
    rw [hr .x29 (by simp)]
    exact hinv.x29

/-! ## The fused `ARR_CONT` at `0x2a0` -/

/-- **`cmp w10, #'"'; b.eq .La_str; DISPATCH_ARR`** at `0x2bc` with `w10 = b`: either way the
    code reaches `base + arrHandler (valueClass b)` (for `"` that is `.La_str` itself). -/
theorem quote_dispatch_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (b : BitVec 8)
    (hpc : s.pc = base + 0x2bc#64) (hrun : s.status = .Running)
    (hx7 : s.readReg64 .x7 = c.tables) (hx10 : s.readReg64 .x10 = b.zeroExtend 64)
    (hsp : s.sp = entry.sp - 432#64) (halign : entry.sp &&& 0xf#64 = 0#64)
    (hnext : ∀ s' : State, s'.pc = base + arrHandler (Stage2Tables.valueClass b.toNat) →
      Keeps [.x11, .x12] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x2bc
  have hf1 := stage2_fetch base stage2_decode_0x2c0
  have hf2 := stage2_fetch base stage2_decode_0x2c4
  have hf3 := stage2_fetch base stage2_decode_0x2c8
  have hf4 := stage2_fetch base stage2_decode_0x2cc
  wp_step
  wp_step
  have hk0 : ∀ (ps : PState) (pc : BitVec 64), Keeps [.x11, .x12] s ((s.setPState ps).setPC pc) :=
    fun ps pc => ⟨by simp [hrun], by simp, fun r _ => by simp, fun i => by simp⟩
  by_cases hq : (BitVec.zeroExtend 32 b == 34#32) = true
  · rw [if_pos hq]
    have hb : b = 34#8 := by simp at hq; bv_decide
    subst hb
    exact hnext _ (by simp [arrHandler, Stage2Tables.valueClass]) (hk0 _ _)
  · rw [if_neg hq]
    refine dispatch_arr_spec base c entry d _ 0x2c4#64 b (by simp) (by simp [hrun]) hf2 hf3 hf4
      (by regs_simp [hx7]) (by regs_simp [hx10]) (by simp [hsp]) halign ?_
    intro s' hpc' hk'
    obtain ⟨r1, r2, r3, r4⟩ := hk'
    obtain ⟨q1, q2, q3, q4⟩ := hk0 (subsPState32 (BitVec.zeroExtend 32 b) 34#32) (base + 708#64)
    exact hnext s' hpc' ⟨r1, r2.trans q2, fun r hr => (r3 r hr).trans (q3 r hr),
      fun i => (r4 i).trans (q4 i)⟩

/-- **The fused `ARR_CONT` after the inline string copy** (`0x2a0 … 0x2cc`): from a state that is
    at `.arrCont` in model state `σ` except for the program counter, the function finishes with
    the model's result, provided every later control point does. (The same case analysis as
    `arr_cont`; after `,` the extra `cmp w10, #'"'; b.eq .La_str` lands where `DISPATCH_ARR` would,
    `quote_dispatch_spec`.) -/
theorem arr_cont_at (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (hwf : c.WellFormed)
    (hpc : s.pc = base + 0x2a0#64)
    (hinv0 : InvExceptPC base c entry .arrCont σ d s)
    (hres : Result (inputOf c.input) (step (inputOf c.input) .arrCont σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) .arrCont σ)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv0
  generalize hs0 : s.setPC (ctlPC base (inputOf c.input) .arrCont) = s0 at hinv0
  have hinv := hinv0
  have hR : ∀ r : Reg, s.readReg64 r = s0.readReg64 r := fun r => by rw [← hs0]; simp
  have hrun : s.status = .Running := by have := hinv.running; rw [← hs0] at this; simpa using this
  have hspS : s.sp = s0.sp := by rw [← hs0]; simp
  have hvS : ∀ i, s.readVReg128 i = s0.readVReg128 i := fun i => by rw [← hs0]; simp
  have hsp : s.sp = entry.sp - 432#64 := hspS.trans hinv.sp
  have halign := hinv.sp_aligned
  have hnowrap := hwf.idx_no_wrap
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hf0 := stage2_fetch base stage2_decode_0x2a0
  have hf1 := stage2_fetch base stage2_decode_0x2a4
  have hf2 := stage2_fetch base stage2_decode_0x2a8
  have hf3 := stage2_fetch base stage2_decode_0x2ac
  have hf4 := stage2_fetch base stage2_decode_0x2b0
  have hf5 := stage2_fetch base stage2_decode_0x2b4
  have hf6 := stage2_fetch base stage2_decode_0x2b8
  have hf10 := stage2_fetch base stage2_decode_0xa18
  have hf11 := stage2_fetch base stage2_decode_0xa1c
  have hf12 := stage2_fetch base stage2_decode_0xa20
  have hp : (idxFinal c σ.k).toNat < c.input.size := by
    rw [idxFinal_toNat c hwf σ.k hn0]
    have hlt := (index_facts c.input).2
    split
    · rename_i h
      exact hlt _ h
    · exact hlt 0 hn0
  unfold Run
  refine next_spec base c entry d s 0x2a0#64 σ.k hpc hrun hf0 hf1 ((hR .x2).trans hinv.x2)
    (by omega) ((hR .x0).trans hinv.x0) hp ?_
  intro s1 hpc1 hkeep1 h2 h9 h10
  obtain ⟨hrun1, hsp1, hr1, hv1⟩ := hkeep1
  simp only [BitVec.reduceAdd] at hpc1
  have hx18 : s1.readReg64 .x18 = entry.readReg64 .x18 :=
    (hr1 .x18 (by simp)).trans ((hR _).trans hinv.x18)
  -- the byte is neither `,` nor `]`: `.Larr_not_comma` → `.Lfail`
  have fail_tail : ∀ w : BitVec 8, s1.readReg64 .x10 = w.zeroExtend 64 → w ≠ 44#8 → w ≠ 93#8 →
      SepWP (machineCode base) (returnAddress entry) s1 (LiveMemory base c entry d)
        (FinalPost c entry none) := by
    intro w hw10 hw1 hw2
    clear h10 h9 h2
    wp_step
    wp_step
    have hc1 : (BitVec.zeroExtend 32 w != 44#32) = true := by simp; bv_decide
    rw [if_pos hc1]
    wp_step
    wp_step
    have hc2 : (BitVec.zeroExtend 32 w != 93#32) = true := by simp; bv_decide
    rw [if_pos hc2]
    exact fail_exit base c entry d _ (by simp) (by simp [hrun1]) (by simp [hsp1, hsp]) halign
      (by simp [hx18]) (fun i h1 h2 => by simp [hv1, hvS, hinv.vregs i h1 h2]) hinv.sized
  by_cases hlt : σ.k < c.indices.size
  · have hpk : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
      rw [idxFinal_toNat c hwf σ.k hn0]
      simp only [hlt, ite_true, Array.getD, dif_pos hlt]
      rfl
    rw [hpk] at h10 h9
    have hstep : step (inputOf c.input) .arrCont σ =
        (if byte (inputOf c.input) c.indices[σ.k] == 0x2c then
          match SimdJson.Model.Stage2.next (inputOf c.input)
              { σ with k := σ.k + 1, count := σ.count + 1 } with
          | none => .fail
          | some (p, _, s) => .next (.arrValue p) s
        else if byte (inputOf c.input) c.indices[σ.k] == 0x5d then
          .next .arrClose { σ with k := σ.k + 1 }
        else .fail) := by
      simp only [step, next_some hlt]
      rfl
    rw [hstep] at hres hcont
    by_cases hb1 : byte (inputOf c.input) c.indices[σ.k] = 0x2c
    · -- `,`: the next element
      simp only [hb1, beq_self_eq_true, ite_true] at hres hcont
      rw [hb1] at h10
      sym_block
      have hj1 : σ.k + 1 < c.indices.size + 8 := by omega
      have hp1 : (idxFinal c (σ.k + 1)).toNat < c.input.size := by
        rw [idxFinal_toNat c hwf _ hn0]
        have hlt' := (index_facts c.input).2
        split
        · rename_i h; exact hlt' _ h
        · exact hlt' 0 hn0
      refine next_spec base c entry d _ 0x2b4#64 (σ.k + 1) (by simp) (by simp [hrun1]) hf5 hf6
        (by simp [h2]) hj1 (by simp; rw [hr1 .x0 (by simp), hR]; exact hinv.x0) hp1 ?_
      intro s3 hpc3 hkeep3 h2' h9' h10'
      obtain ⟨hrun3, hsp3, hr3, hv3⟩ := hkeep3
      simp only [BitVec.reduceAdd] at hpc3
      -- registers of `s3` that come from `s0` (all but `x2, x9, x10, x29` and the flags)
      have hk3 : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10, .x29] → s3.readReg64 r = s0.readReg64 r := by
        intro r hr
        have hr' : r ∉ [Reg.x2, .x9, .x10] := by
          intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h <;> simp [h]
        have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
        rw [hr3 r hr']
        simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
          Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h29]
        exact (hr1 r hr').trans (hR r)
      have hx29 : s3.readReg64 .x29 = BitVec.ofNat 64 (σ.count + 1) := by
        rw [hr3 .x29 (by simp)]
        simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
          Arm64.State.readReg64_setPState]
        regs_simp [hr1 .x29 (by simp), hR, hinv.x29]
        apply BitVec.eq_of_toNat_eq; simp
      have hsp3' : s3.sp = s0.sp := by rw [hsp3]; simp [hsp1, hspS]
      have hv3' : ∀ i, s3.readVReg128 i = s0.readVReg128 i := fun i => by rw [hv3]; simp [hv1, hvS]
      by_cases hlt2 : σ.k + 1 < c.indices.size
      · -- another element: dispatch on its first byte
        have hpk1 : (idxFinal c (σ.k + 1)).toNat = c.indices[σ.k + 1] := by
          rw [idxFinal_toNat c hwf _ hn0]
          simp only [hlt2, ite_true, Array.getD, dif_pos hlt2]
          rfl
        rw [hpk1] at h9' h10'
        have hnext2 : SimdJson.Model.Stage2.next (inputOf c.input)
            { σ with k := σ.k + 1, count := σ.count + 1 } =
            some (c.indices[σ.k + 1], byte (inputOf c.input) c.indices[σ.k + 1],
              { σ with k := σ.k + 1 + 1, count := σ.count + 1 }) :=
          next_some (σ := { σ with k := σ.k + 1, count := σ.count + 1 }) hlt2
        rw [hnext2] at hcont
        refine quote_dispatch_spec base c entry d s3 _ hpc3 hrun3
          (by rw [hk3 .x7 (by simp)]; exact hinv.x7) h10' (by rw [hsp3']; exact hinv.sp)
          halign ?_
        intro s4 hpc4 hkeep4
        obtain ⟨hrun4, hsp4, hr4, hv4⟩ := hkeep4
        have hok' : StateOk c (inputOf c.input) (.arrValue c.indices[σ.k + 1])
            { σ with k := σ.k + 1 + 1, count := σ.count + 1 } := by
          have hroom := hok.tape_room
          have hstr := hok.str_room
          simp only [pendingWords, pendingStrBytes] at hroom hstr
          have hm1 := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hlt
          have hm2 := idx_getD_lt c (a := σ.k) (b := σ.k + 1) (by omega) hlt2
          refine ⟨by simp, by show σ.k + 1 + 1 ≤ c.indices.size; omega,
            by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
            by simp; have := hok.count_le; omega, ?_, hok.bs_le,
            bs_first_of hok _ (by simp; omega) (by simp; omega),
            fun p hp => by
              simp only [Ctl.arrValue.injEq, reduceCtorEq, or_false] at hp
              subst hp; show (inputOf c.input).idx.getD (σ.k + 1 + 1 - 1) 0 = _
              rw [show σ.k + 1 + 1 - 1 = σ.k + 1 by omega, idx_getD_eq c hlt2],
            fun _ => (hok.chain (by simp)).mono_k (by simp; omega), fun _ => hok.root_open (by simp)⟩
          simp only [pendingStrBytes, Nat.add_sub_cancel]
          omega
        refine hcont _ _ d _ (Reach.here _ _) ?_
        refine inv_transfer hinv hok' ?_ hrun4 (by rw [hsp4, hsp3']) ?_
          (fun i => by rw [hv4, hv3']) (by rw [hr4 .x2 (by simp), h2'])
          (by rw [hr4 .x29 (by simp), hx29]) ?_ rfl rfl rfl rfl rfl
        · rw [hpc4]; simp [ctlPC, classAt]
        · intro r hr
          have hr' : r ∉ [Reg.x2, .x9, .x10, .x29] := by
            intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | h | h | h <;> simp [h]
          have hr'' : r ∉ [Reg.x11, .x12] := by
            intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | h <;> simp [h]
          rw [hr4 r hr'', hk3 r hr']
        · intro p hp
          simp only [Ctl.arrValue.injEq, reduceCtorEq, or_false] at hp
          subst hp
          exact ⟨by rw [hr4 .x9 (by simp), h9'], by rw [hr4 .x10 (by simp), h10']⟩
      · -- the indices are exhausted: the sentinel is `[` or `{`, and the open rejects it
        have hkn1 : σ.k + 1 = c.indices.size := by omega
        have hnext2 : SimdJson.Model.Stage2.next (inputOf c.input)
            { σ with k := σ.k + 1, count := σ.count + 1 } = none :=
          next_none (σ := { σ with k := σ.k + 1, count := σ.count + 1 }) hlt2
        rw [hnext2] at hres
        rw [result_fail hres]
        have hpk1 : (idxFinal c (σ.k + 1)).toNat = c.indices[0] := by
          rw [idxFinal_toNat c hwf _ hn0]
          simp only [hlt2, ite_false, Array.getD, dif_pos hn0]
          rfl
        rw [hpk1] at h10'
        have hroot := hok.root_open (by simp)
        rw [idx_getD_eq c hn0] at hroot
        refine quote_dispatch_spec base c entry d s3 _ hpc3 hrun3
          (by rw [hk3 .x7 (by simp)]; exact hinv.x7) h10' (by rw [hsp3']; exact hinv.sp)
          halign ?_
        intro s4 hpc4 hkeep4
        obtain ⟨hrun4, hsp4, hr4, hv4⟩ := hkeep4
        clear h10 h9 h2 h10' h9'
        refine sentinel_open_fail' base c entry d s4 _ (σ.k + 2) hwf hroot (by simpa using hpc4)
          hrun4 (by rw [hsp4, hsp3']; exact hinv.sp) halign
          (by rw [hr4 .x18 (by simp), hk3 .x18 (by simp)]; exact hinv.x18)
          (fun i h1 h2 => by rw [hv4, hv3']; exact hinv.vregs i h1 h2) hinv.sized
          (by rw [hr4 .x2 (by simp), h2']) (by rw [hr4 .x3 (by simp), hk3 .x3 (by simp)]; exact hinv.x3)
          (by omega) (by omega)
    · by_cases hb2 : byte (inputOf c.input) c.indices[σ.k] = 0x5d
      · -- `]`: close the array
        simp only [hb1, hb2, beq_self_eq_true, ite_true, ite_false, beq_iff_eq] at hres hcont
        rw [if_neg (by decide)] at hcont
        rw [hb2] at h10
        sym_block
        have hok' : StateOk c (inputOf c.input) .arrClose { σ with k := σ.k + 1 } := by
          have hroom := hok.tape_room
          have hstr := hok.str_room
          simp only [pendingWords, pendingStrBytes] at hroom hstr
          have hmono := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hlt
          refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
            by simp [pendingWords]; omega, hok.tape_pos,
            hok.scope_lt, by simp; have := hok.count_le; omega, ?_, hok.bs_le,
            bs_first_of hok _ (by simp) (by simp; omega), fun p hp => by simp at hp,
            fun _ => (hok.chain (by simp)).mono_k (by simp), fun _ => hok.root_open (by simp)⟩
          simp only [pendingStrBytes, Nat.add_sub_cancel]
          omega
        refine hcont .arrClose { σ with k := σ.k + 1 } d _ (Reach.here _ _) ?_
        refine inv_transfer hinv hok' (by simp [ctlPC]) (by simp [hrun1]) (by simp [hsp1, hspS]) ?_
          (fun i => by simp [hv1, hvS]) ?_ ?_ (fun p hp => by simp at hp) rfl rfl rfl rfl rfl
        · intro r hr
          have hr' : r ∉ [Reg.x2, .x9, .x10] := by
            intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | h | h <;> simp [h]
          simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
            Arm64.State.readReg64_setPState]
          exact (hr1 r hr').trans (hR r)
        · simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
            Arm64.State.readReg64_setPState, h2]
        · simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
            Arm64.State.readReg64_setPState]
          rw [hr1 .x29 (by simp), hR, hinv.x29]
      · simp only [hb1, hb2, beq_iff_eq, ite_false] at hres
        rw [result_fail hres]
        refine fail_tail _ h10 ?_ ?_
        · intro h; apply hb1; exact UInt8.toBitVec_inj.mp h
        · intro h; apply hb2; exact UInt8.toBitVec_inj.mp h
  · -- the indices are exhausted: the sentinel's byte is `[` or `{`
    have hkn' : σ.k = c.indices.size := by omega
    have hpk : (idxFinal c σ.k).toNat = c.indices[0] := by
      rw [idxFinal_toNat c hwf σ.k hn0]
      simp only [hlt, ite_false, Array.getD, dif_pos hn0]
      rfl
    have hstep : step (inputOf c.input) .arrCont σ = .fail := by
      simp only [step, next_none hlt]
    rw [hstep] at hres
    rw [result_fail hres]
    rw [hpk] at h10
    have hroot := hok.root_open (by simp)
    have h0 : (inputOf c.input).idx.getD 0 0 = c.indices[0] := by
      show c.indices.getD 0 0 = _
      simp only [Array.getD, dif_pos hn0]; rfl
    rw [h0] at hroot
    refine fail_tail _ h10 ?_ ?_
    · rcases hroot with h | h <;> rw [h] <;> decide
    · rcases hroot with h | h <;> rw [h] <;> decide

/-! ## `.La_str` -/

/-- **A string in an array** (`.La_str`: `STRING .La_str_slow`, then the fused `ARR_CONT` at
    `0x2a0`; the slow label `bl .Lstring_slow; b .Larray_continue`), given the contract of
    `.Lstring_slow`. -/
theorem arr_string (hSlow : StringSlowStatement) : ArrStringStatement := by
  intro base c entry ctl σ d s r hwf happ hinv hres hcont
  cases ctl with
  | arrValue p =>
    simp only [arrValueOf, List.mem_singleton] at happ
    have hcls : Stage2Tables.valueClass (byte (inputOf c.input) p).toNat = 2 := happ
    have hq : byte (inputOf c.input) p = 0x22 := valueClass_two _ hcls
    have hok := hinv.ok
    have hn := indices_size_le c
    have hsz := hwf.size_lt_2GiB
    have hk1 : 1 ≤ σ.k := hok.k_pos
    have hkn : σ.k ≤ c.indices.size := hok.k_le
    have hn0 : 0 < c.indices.size := by omega
    have hvp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p := hok.value_at p (Or.inl rfl)
    have hroom : σ.str.size + 3 ≤ 3 * (p + 1) := by
      have := hok.str_room
      simp only [pendingStrBytes] at this
      rw [hvp] at this
      exact this
    have hp32 : p < 2 ^ 32 := by
      have e : (inputOf c.input).idx.getD (σ.k - 1) 0 = c.indices[σ.k - 1] :=
        idx_getD_eq c (by omega)
      have h2 : c.indices[σ.k - 1] < c.input.size :=
        (index_facts c.input).2 (σ.k - 1) (show σ.k - 1 < c.indices.size by omega)
      omega
    have hsome : ∀ σ', stringAt (inputOf c.input) σ p = some σ' →
        step (inputOf c.input) (.arrValue p) σ = .next .arrCont σ' := by
      intro σ' h; simp [step, SimdJson.Model.Stage2.value, hcls, h]
    have hnone : stringAt (inputOf c.input) σ p = none →
        step (inputOf c.input) (.arrValue p) σ = .fail := by
      intro h; simp [step, SimdJson.Model.Stage2.value, hcls, h]
    have hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p := (hinv.x9 p (Or.inl rfl)).1
    have hpc : s.pc = base + 0x244#64 := by
      rw [hinv.pc]; simp [ctlPC, classAt, hcls, arrHandler]
    unfold Run
    refine string_prefix_spec base c entry d s 0x244#64 _ _ (base + 0x2d0#64) σ.k p hpc
      hinv.running (stage2_fetch base stage2_decode_0x244) (stage2_fetch base stage2_decode_0x248)
      (stage2_fetch base stage2_decode_0x24c) (stage2_fetch base stage2_decode_0x250)
      (stage2_fetch base stage2_decode_0x254) (stage2_fetch base stage2_decode_0x258)
      (stage2_fetch base stage2_decode_0x25c) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
      hinv.x2 (by omega) hx9 hp32 ?_ ?_
    · -- the slow label
      intro s' hpc' hk' hx2' hx11' hx12'
      have hx8 : s'.readReg64 .x8 = s.readReg64 .x8 := hk'.2.2.1 .x8 (by simp)
      refine string_slow_site hSlow base c entry .arrCont σ d s' r p (base + 0x2d0#64) 0x170c#64 0x71c#64 hwf (Or.inl rfl) hpc' hk'.1 (stage2_fetch base stage2_decode_0x2d0) ?_ ?_ ?_ (inv_arr_start hinv hk') hx2' hvp hq (by rw [hk'.2.2.1 .x9 (by simp)]; exact hx9) hx11' ?_ hroom ?_
      · rw [BitVec.add_assoc]; exact stage2_fetch base stage2_decode_0x2d4
      · rw [BitVec.add_assoc]; rfl
      · simp only [ctlPC, BitVec.add_assoc]; rfl
      · intro hk hle
        have e1 : (idxFinal c σ.k).toNat = (inputOf c.input).idx.getD σ.k 0 := by
          rw [idxFinal_toNat c hwf σ.k hn0, if_pos hk]; rfl
        have hm := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hk
        have hq32 := (idxFinal c σ.k).isLt
        rw [hx8] at hle
        obtain ⟨a, b⟩ := hx12' hle
        have e : ((idxFinal c σ.k).toNat + 2 ^ 32 - p - 1) % 2 ^ 32 = (idxFinal c σ.k).toNat - p - 1 := by omega
        rw [e] at a b
        exact ⟨a, b⟩
      · split
        · rename_i σ' hσ
          intro d' s'' hi
          exact hcont _ _ d' s'' (by rw [hsome σ' hσ]; exact Reach.here _ _) hi
        · rename_i hσ
          rw [hnone hσ] at hres
          exact result_fail hres
    · -- the inline copy, then the fused tail
      intro s' hpc' hk' hx2' hx11' hle hlen hx12 hx15
      refine string_inline_spec base c entry .arrCont σ d s' 0x244#64 p hwf (Or.inl rfl) hpc' hk'.1 (stage2_fetch base stage2_decode_0x260) (stage2_fetch base stage2_decode_0x264) (stage2_fetch base stage2_decode_0x268) (stage2_fetch base stage2_decode_0x26c) (stage2_fetch base stage2_decode_0x270) (stage2_fetch base stage2_decode_0x274) (stage2_fetch base stage2_decode_0x278) (stage2_fetch base stage2_decode_0x27c) (stage2_fetch base stage2_decode_0x280) (stage2_fetch base stage2_decode_0x284) (stage2_fetch base stage2_decode_0x288) (stage2_fetch base stage2_decode_0x28c) (stage2_fetch base stage2_decode_0x290) (stage2_fetch base stage2_decode_0x294) (stage2_fetch base stage2_decode_0x298) (stage2_fetch base stage2_decode_0x29c) (inv_arr_start hinv hk') hx2' hvp (by rw [hk'.2.2.1 .x9 (by simp)]; exact hx9) (by rw [hk'.2.2.1 .x8 (by simp)]; exact hle) hlen hx12 hx15 hroom ?_
      intro σ' d' s'' hσ hinv' hpc''
      have hst := hsome σ' hσ
      rw [hst] at hres hcont
      refine arr_cont_at base c entry σ' d' s'' r hwf (by rw [hpc'']; rfl) hinv' (by cases hres; assumption) ?_
      intro ctl' σ'' d'' s''' hreach hi
      exact hcont ctl' σ'' d'' s''' (Reach.later hreach) hi
  | _ => simp [arrValueOf] at happ

end SimdJson.Stage2
