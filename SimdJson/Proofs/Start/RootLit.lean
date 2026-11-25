import SimdJson.Proofs.Start.RootStr
import SimdJson.Proofs.Stage2ArrLit

/-!
# Stage 2 entry: a root literal (`.Lroot_lit`)

`add x12, x12, x15; cmp x12, x1; b.hi .Lfail; b.eq 1f; ldrb w13, [x12]; ldrb w13, [x25, x13];
cbz w13, .Lfail; 1: str x14, [x4], #8; b .Ldocument_end`, after the literal's bytes matched.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  initial spells rootTerminatedAt terminatedAt isTerminator literalOf)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

/-- **`Inv` at `.Ldocument_end` after a root scalar's one tape word.** -/
theorem st_inv_push_doc {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s s' : State} (w : UInt64)
    (hinv : InvExceptPC base c entry .docEnd σ d s)
    (hpc' : s'.pc = ctlPC base (inputOf c.input) .docEnd) (hrun' : s'.status = .Running)
    (hsp' : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i)
    (hx4 : s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)))
    (hroom : σ.tape.size + 1 ≤ 2 * σ.k + 1) :
    Inv base c entry .docEnd { σ with tape := σ.tape.push w }
      { d with tape := u64Set d.tape σ.tape.size w.toBitVec } s' := by
  unfold InvExceptPC at hinv
  have hok := hinv.ok
  have k : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      s'.readReg64 r = (s.setPC (ctlPC base (inputOf c.input) .docEnd)).readReg64 r :=
    fun r hr => by rw [hregs r hr]; simp
  have kv : ∀ i, s'.readVReg128 i = (s.setPC (ctlPC base (inputOf c.input) .docEnd)).readVReg128 i :=
    fun i => by rw [hv]; simp
  have hstr := hok.str_room
  simp only [pendingStrBytes] at hstr
  have hok' : StateOk c (inputOf c.input) .docEnd { σ with tape := σ.tape.push w } :=
    ⟨hok.k_pos, hok.k_le, by simp [pendingWords]; omega, by simp,
      by simp; have := hok.scope_lt; omega, hok.count_le,
      by show σ.str.size + 0 ≤ 3 * ((inputOf c.input).idx.getD (σ.k - 1) 0 + 1); omega,
      hok.bs_le, hok.bs_first, fun p hp => by simp at hp, fun h => absurd rfl h,
      fun h => absurd rfl h⟩
  refine
    { ok := hok',
      sized := ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩,
      pc := hpc', running := hrun', sp := hsp'.trans (by simpa using hinv.sp),
      sp_aligned := hinv.sp_aligned,
      x18 := (k .x18 (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (kv i).trans (hinv.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hinv.x0, x1 := (k .x1 (by simp)).trans hinv.x1,
      x2 := (k .x2 (by simp)).trans hinv.x2, x3 := (k .x3 (by simp)).trans hinv.x3,
      x4 := by rw [hx4]; simp,
      x5 := (k .x5 (by simp)).trans hinv.x5,
      x6 := (k .x6 (by simp)).trans hinv.x6, x7 := (k .x7 (by simp)).trans hinv.x7,
      x16 := (k .x16 (by simp)).trans hinv.x16,
      x17 := (k .x17 (by simp)).trans hinv.x17, x28 := (k .x28 (by simp)).trans hinv.x28,
      x8 := by rw [k .x8 (by simp)]; exact hinv.x8,
      x29 := (k .x29 (by simp)).trans hinv.x29,
      v25 := by rw [kv]; exact hinv.v25,
      x9 := fun p hp => by simp at hp,
      x19 := (k .x19 (by simp)).trans hinv.x19, x20 := (k .x20 (by simp)).trans hinv.x20,
      x21 := (k .x21 (by simp)).trans hinv.x21, x22 := (k .x22 (by simp)).trans hinv.x22,
      x23 := (k .x23 (by simp)).trans hinv.x23, x24 := (k .x24 (by simp)).trans hinv.x24,
      x25 := (k .x25 (by simp)).trans hinv.x25, x26 := (k .x26 (by simp)).trans hinv.x26,
      x27 := (k .x27 (by simp)).trans hinv.x27,
      v16 := (kv _).trans hinv.v16, v17 := (kv _).trans hinv.v17, v18 := (kv _).trans hinv.v18,
      v19 := (kv _).trans hinv.v19, v20 := (kv _).trans hinv.v20, v21 := (kv _).trans hinv.v21,
      v22 := (kv _).trans hinv.v22, v23 := (kv _).trans hinv.v23, v24 := (kv _).trans hinv.v24,
      tape := ?_,
      str := hinv.str }
  intro i hi h1
  simp only [Array.size_push] at hi
  simp only [u64Set]
  by_cases he : i = σ.tape.size
  · subst he; simp
  · rw [if_neg he, Array.getElem_push_lt (by omega)]
    exact hinv.tape i (by omega) h1

theorem st_spells_true (c : Call) (p : Nat) (lit : List UInt8)
    (hle : p + lit.length ≤ c.input.size)
    (hmatch : ∀ i, i < lit.length → padByte c (p + i) = (lit.getD i 0).toBitVec) :
    spells (inputOf c.input) p lit = true := by
  simp only [spells, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq, st_inputOf_size]
  refine ⟨decide_eq_true hle, fun i hi => ?_⟩
  have := hmatch i hi
  rw [padByte_lt c (by omega)] at this
  exact UInt8.toBitVec_inj.mp this

theorem st_terminator_01 (b : Nat) :
    Stage2Tables.terminator b = 0 ∨ Stage2Tables.terminator b = 1 := by
  unfold Stage2Tables.terminator; split <;> simp

/-- `fail_exit` from `InvExceptPC` at `.docEnd` once the code is at `.Lfail`. -/
theorem st_fail_invx {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s s' : State} (hinv : InvExceptPC base c entry .docEnd σ d s)
    (hpc : s'.pc = base + Stage2Labels.fail) (hrun : s'.status = .Running) (hsp : s'.sp = s.sp)
    (h18 : s'.readReg64 .x18 = s.readReg64 .x18)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) :
    Run base c entry none s' (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv
  exact fail_exit base c entry d s' hpc hrun (hsp.trans (by simpa using hinv.sp)) hinv.sp_aligned
    (h18.trans (by simpa using hinv.x18)) (fun i h1 h2 => (hv i).trans (by simpa using hinv.vregs i h1 h2))
    hinv.sized

/-- `ldrb wt, [xn]`. -/
theorem st_step_ldrb_off0 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt rn : BitVec 5} {v : BitVec 8}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr rn) 0#64)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad8 a P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) (v.zeroExtend 64)).setPC (base + k'))
      P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr8 (ea := a) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

set_option maxHeartbeats 1000000 in
/-- **`.Lroot_lit`** (`0x18f4`): the literal `lit` (tag `tag`, `len` bytes) matched at `p`. -/
theorem st_root_lit_tail (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat) (tag : UInt8) (lit : List UInt8)
    (hwf : c.WellFormed) (hpc : s.pc = base + Stage2Labels.root_lit)
    (hinv : InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s)
    (hp : (inputOf c.input).idx.getD 0 0 = p) (hL4 : 4 ≤ lit.length) (hL5 : lit.length ≤ 5)
    (hmatch : ∀ i, i < lit.length → padByte c (p + i) = (lit.getD i 0).toBitVec)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 p)
    (hx15 : s.readReg64 .x15 = BitVec.ofNat 64 lit.length)
    (hx14 : s.readReg64 .x14 = (Tape.word tag 0).toBitVec)
    (hres : Result (inputOf c.input)
      (if spells (inputOf c.input) p lit && rootTerminatedAt (inputOf c.input) (p + lit.length)
        then .next .docEnd { st_σ1 (inputOf c.input) with
          tape := (st_σ1 (inputOf c.input)).tape.push (Tape.word tag 0) }
        else .fail) r)
    (hcont : Continues base c entry r
      (if spells (inputOf c.input) p lit && rootTerminatedAt (inputOf c.input) (p + lit.length)
        then .next .docEnd { st_σ1 (inputOf c.input) with
          tape := (st_σ1 (inputOf c.input)).tape.push (Tape.word tag 0) }
        else .fail)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hinv0 := hinv
  unfold InvExceptPC at hinv0
  have hok := hinv0.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hnw := hwf.input_no_wrap
  have hn0 : 0 < c.indices.size := by have h := hok.k_le; change 1 ≤ c.indices.size at h; omega
  have hpi : p < c.input.size := by
    rw [← hp, idx_getD_eq c hn0]; exact (index_facts c.input).2 0 hn0
  have hrun : s.status = .Running := by have := hinv0.running; simpa using this
  have hx1 : s.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size := by
    have := hinv0.x1; simpa using this
  have hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * 1) := by
    have := hinv0.x4; simpa [initial] using this
  have hx25 : s.readReg64 .x25 = c.tables + 256#64 := by have := hinv0.x25; simpa using this
  have hf0 := stage2_fetch base st_decode_0x18f4
  have hf1 := stage2_fetch base st_decode_0x18f8
  have hf2 := stage2_fetch base st_decode_0x18fc
  have hf3 := stage2_fetch base st_decode_0x1900
  have hf4 := stage2_fetch base st_decode_0x1904
  have hf5 := stage2_fetch base st_decode_0x1908
  have hf6 := stage2_fetch base st_decode_0x190c
  have hf7 := stage2_fetch base st_decode_0x1910
  have hf8 := stage2_fetch base st_decode_0x1914
  generalize hL : lit.length = len at *
  unfold Run
  wp_step
  wp_step
  have ha : c.buf + BitVec.ofNat 64 p + BitVec.ofNat 64 len = c.buf + BitVec.ofNat 64 (p + len) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ha]
  wp_step
  have hlt_iff : (c.buf + BitVec.ofNat 64 c.input.size).ult (c.buf + BitVec.ofNat 64 (p + len)) =
      decide (c.input.size < p + len) := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := c.input.size) (by omega), Nat.mod_eq_of_lt (a := p + len) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    simp
  rw [hlt_iff]
  by_cases hq : c.input.size < p + len
  · -- past the end of the input: the model's literal is not spelled out
    have hsp : spells (inputOf c.input) p lit = false := by
      simp only [spells, hL]
      have : ¬ (p + len ≤ (inputOf c.input).bytes.size) := by
        rw [st_inputOf_size]; omega
      simp [this]
    simp only [hsp, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hres
    rw [result_fail hres]
    rw [if_pos (by simp [hq])]
    exact st_fail_invx hinv (by simp) (by simp [hrun]) (by simp) (by regs_simp []) (fun i => by simp)
  rw [if_neg (by simp [hq])]
  have hm1 : (st_σ1 (inputOf c.input)).tape.size < c.tapeCap := by
    have := hwf.tape_has_room; simp [initial]; omega
  -- the store and `b .Ldocument_end`, once the literal is accepted
  have hfin : ∀ s' : State, s'.pc = base + 0x1910#64 → s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x12, .x13] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      (spells (inputOf c.input) p lit && rootTerminatedAt (inputOf c.input) (p + len)) = true →
      SepWP (machineCode base) (returnAddress entry) s' (LiveMemory base c entry d)
        (FinalPost c entry r) := by
    intro s' hpc' hrun' hsp' hr' hv' hacc
    rw [if_pos hacc] at hres hcont
    refine step_str64_post8 (k := 0x1910#64) (v := (Tape.word tag 0).toBitVec) hpc' hrun' hf7 (by rw [hr' .x4 (by simp), hx4]; simp [initial])
      (by rw [hr' .x14 (by simp), hx14])
      (live_tape_store64 base c entry d (st_σ1 (inputOf c.input)).tape.size hm1 _) rfl ?_
    intro m
    refine step_b (by simp) (by simp [hrun']) hf8 ?_
    refine hcont _ _ _ _ (Reach.here _ _)
      (st_inv_push_doc (Tape.word tag 0) hinv ?_ ?_ ?_ ?_ ?_ ?_ (by simp [initial]))
    · simp only [ctlPC, Stage2Labels.document_end]
      simp [BitVec.add_assoc]
    · simp [hrun']
    · simp [hsp']
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.1]
      exact hr' r (by simp [hr.2.2.2.2.1, hr.2.2.2.2.2.1])
    · intro i; simp [hv']
    · regs_simp []
      simp [initial, BitVec.add_assoc]
  wp_step
  have heq_iff : (c.buf + BitVec.ofNat 64 (p + len) == c.buf + BitVec.ofNat 64 c.input.size) =
      decide (p + len = c.input.size) := by
    by_cases h : p + len = c.input.size
    · rw [h]; simp
    · have : c.buf + BitVec.ofNat 64 (p + len) ≠ c.buf + BitVec.ofNat 64 c.input.size :=
        ofNat_ne_of_lt (by omega) (by omega) h c.buf
      simp [this, h]
  rw [heq_iff]
  have hsp : p + len ≤ c.input.size → spells (inputOf c.input) p lit = true := by
    intro hle; rw [← hL] at hle; exact st_spells_true c p lit hle (by rw [hL]; exact hmatch)
  by_cases he : p + len = c.input.size
  · rw [if_pos (by simp [he])]
    refine hfin _ (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp) ?_
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.1]
    · rw [hsp (by omega)]
      simp [rootTerminatedAt, he, st_inputOf_size]
  rw [if_neg (by simp [he])]
  have hqlt : p + len < c.input.size := by omega
  have hld := load_input base c entry d (p + len) hqlt
  refine st_step_ldrb_off0 (k := 0x1904#64) (by simp) (by simp [hrun]) hf4 (by regs_simp []) hld
    rfl ?_
  generalize hb : byte (inputOf c.input) (p + len) = b at *
  have hbz : (b.toBitVec.zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  have hlt := load_term base c entry d b.toNat (UInt8.toNat_lt b)
  have ht : c.tables + 256#64 + BitVec.ofNat 64 b.toNat = c.tables + 256#64 + b.toBitVec.zeroExtend 64 := by
    rw [hbz]
  rw [ht] at hlt
  refine step_ldrb_reg (k := 0x1908#64) (by simp) (by simp [hrun]) hf5 (by regs_simp [hx25])
    (by regs_simp []) hlt rfl ?_
  wp_step
  have hrt : rootTerminatedAt (inputOf c.input) (p + len) =
      decide (Stage2Tables.terminator b.toNat = 1) := by
    simp only [rootTerminatedAt, terminatedAt, isTerminator, hb, st_inputOf_size]
    simp [he, hqlt]
    have : (p + len == c.input.size) = false := by simp [he]
    rw [this, Bool.false_or]
    cases h : Stage2Tables.terminator b.toNat == 1 <;> simp_all
  rcases st_terminator_01 b.toNat with h0 | h1
  · rw [if_pos (by simp [h0])]
    have hfl : (spells (inputOf c.input) p lit && rootTerminatedAt (inputOf c.input) (p + len)) =
        false := by rw [hrt, h0]; simp
    simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hres
    rw [result_fail hres]
    exact st_fail_invx hinv (by simp) (by simp [hrun]) (by simp) (by regs_simp []) (fun i => by simp)
  · rw [if_neg (by simp [h1])]
    refine hfin _ (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp) ?_
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.1, Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2]
    · rw [hsp (by omega), hrt, h1]; rfl

end SimdJson.Stage2
