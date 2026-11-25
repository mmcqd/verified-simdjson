import SimdJson.Proofs.Stage2Basic
import SimdJson.Proofs.Stage2IndexAdj
import SimdJson.Proofs.Stage2IndexRun

/-!
# Stage 2: literals in arrays

* `arr_comma_value_spec`: the macro `ARR_COMMA_VALUE` at any site (after a scalar in an array,
  with `,` right after it in the text);
* `arr_cont_limit`: `.Larray_continue` with every index entry consumed fails;
* `arr_literal : ArrLiteralStatement`: `.La_true`, `.La_null`, `.La_false`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)
open SimdJson.Proofs.FlattenAsm (u32Buf)

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree arrlit [0x8ec → 0x9ec]

/-! ## Loads -/

/-- Byte `i` of the input followed by its 64 bytes of padding (what the kernel reads at
    `buf + i`). -/
def padByte (c : Call) (i : Nat) : BitVec 8 :=
  (SimdJson.Proofs.Stage1Bridge.inputBytes c.input ++ c.padding).getD i 0#8

theorem padByte_lt (c : Call) {i : Nat} (hi : i < c.input.size) :
    padByte c i = (byte (inputOf c.input) i).toBitVec := by
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  unfold padByte
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  simp [SimdJson.Proofs.Stage1Bridge.inputBytes, byte, inputOf, hi]

/-- The 8 bytes at `buf + p` (input and padding), `p + 8 ≤ len + 64`. -/
theorem load_input64 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (p : Nat)
    (hwf : c.WellFormed) (hp : p + 8 ≤ c.input.size + 64) :
    SepLoad64 (c.buf + BitVec.ofNat 64 p) (LiveMemory base c entry d)
      (pack64 (padByte c p) (padByte c (p + 1)) (padByte c (p + 2)) (padByte c (p + 3))
        (padByte c (p + 4)) (padByte c (p + 5)) (padByte c (p + 6)) (padByte c (p + 7))) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad64.left (SepLoad64.left ?_)
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  have hpad := hwf.padding_length
  have h := SepLoad64.of_pointsToBytesRO (a := c.buf + BitVec.ofNat 64 p)
    (P := (c.buf ↦ᵣ (SimdJson.Proofs.Stage1Bridge.inputBytes c.input ++ c.padding)) ∗ emp)
    (F := emp) (off := p) rfl (by simp; omega) rfl
  rw [sepConj_emp] at h
  exact h

/-- The terminator table: `[tables + 256 + b] = terminator b`. -/
theorem load_term (base : BitVec 64) (c : Call) (entry : State) (d : Data) (b : Nat)
    (hb : b < 256) :
    SepLoad8 (c.tables + 256#64 + BitVec.ofNat 64 b) (LiveMemory base c entry d)
      (BitVec.ofNat 8 (Stage2Tables.terminator b)) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad8.left (SepLoad8.right (SepLoad8.right (SepLoad8.right ?_)))
  have h := SepLoad8.of_pointsToBytesRO (a := c.tables + 256#64 + BitVec.ofNat 64 b)
    (P := (c.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec) ∗ emp) (F := emp)
    (off := 256 + b) rfl (by simp [Stage2Tables.tableBytes, Stage2Tables.size]; omega)
    (by rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp)
  rw [sepConj_emp] at h
  have hv : (Stage2Tables.tableBytes.map UInt8.toBitVec).getD (256 + b) 0#8 =
      BitVec.ofNat 8 (Stage2Tables.terminator b) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, Stage2Tables.tableBytes, List.getElem?_map,
      List.getElem?_range (by simp [Stage2Tables.size]; omega)]
    have h1 : ¬ 256 + b < 256 := by omega
    have h2 : 256 + b < 512 := by omega
    have h3 : 256 + b - 256 = b := by omega
    simp only [Stage2Tables.byteAt, h1, h2, h3, ite_false, ite_true, Option.map_some,
      Option.getD_some]
    have : Stage2Tables.terminator b < 256 := by unfold Stage2Tables.terminator; split <;> omega
    apply BitVec.eq_of_toNat_eq; simp
  rw [hv] at h
  exact h

/-- `ldr wt, [xn, #imm]`. -/
theorem step_ldr32_off {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 32}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W32 .W32 false (.gpr rt) (.Offset (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad32 (a + imm) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) (v.zeroExtend 64)).setPC (base + k'))
      P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr32 (ea := a + imm) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

/-- `ldr xt, [xn, #imm]`. -/
theorem step_ldr64_off {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad64 (a + imm) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) v).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr64 (ea := a + imm) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-! ## Failing on a sentinel -/

/-- **A sentinel dispatched as an array element**: the sentinel's byte is `[` or `{`, so the
    code is at `.La_lb` or `.La_lc`, whose first check `cmp x2, x3; b.hi .Lfail` fails because the
    cursor `x2 = idx + 4 m` is past the end `x3 = idx + 4 n`. -/
theorem sentinel_open_fail (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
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

/-- **`.Larray_continue` with every index entry consumed fails**: its `NEXT` reads a sentinel,
    whose byte (`[` or `{`, `StateOk.root_open`) is neither `,` nor `]`. (The failing path of
    `arr_cont`.) -/
theorem arr_cont_limit {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s : State} (hwf : c.WellFormed) (hinv : Inv base c entry .arrCont σ d s)
    (hk : σ.k = c.indices.size) :
    Run base c entry none s (LiveMemory base c entry d) := by
  have hstep : step (inputOf c.input) .arrCont σ = .fail := by
    simp only [step, next_none (c := c) (σ := σ) (by omega)]
  refine arr_cont base c entry .arrCont σ d s none hwf rfl hinv (by rw [hstep]; exact Result.fail) ?_
  intro ctl' σ' d' s' hreach
  rw [hstep] at hreach
  cases hreach

/-! ## `ARR_COMMA_VALUE` -/

/-- **`ARR_COMMA_VALUE`** at the site `base + k` (`add x29, x29, #1; ldr w9, [x2, #4];
    add x2, x2, #8; ldrb w10, [x0, x9]; DISPATCH_ARR`), used right after a scalar in an array was
    pushed (model state `σ₁` at `.arrCont`) when the byte after the scalar is `,`. The hypothesis
    `hcomma` says the index entry `σ₁.k` (if there is one) is that comma: the code skips it
    without reading it and dispatches on entry `σ₁.k + 1`, which is the model's
    `.arrCont → .arrValue p'` step (or, when there is no such entry, a sentinel, and fails). The
    machine state is `s`; `Inv` holds for it except for the `pc` (and the scratch registers it
    does not constrain at `.arrCont`). -/
theorem arr_comma_value_spec (base : BitVec 64) (c : Call) (entry : State) (σ₁ : S) (d : Data)
    (s : State) (r : Option (Array UInt64 × Array UInt8)) (k : BitVec 64) (hwf : c.WellFormed)
    (hpc : s.pc = base + k)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W64 .ADD (.gpr 29#5) (.gpr 29#5) 1#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 2#5) 4#64)))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 8#12 false))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 7#5) (.gpr 10#5) .UXTX 0)))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.ldr .W64 .X64 false (.gpr 12#5) (.RegOffset .sp (.gpr 11#5) .UXTX 3)))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.br (.gpr 12#5)))
    (hinv : Inv base c entry .arrCont σ₁ d (s.setPC (base + Stage2Labels.array_continue)))
    (hcomma : ∀ h : σ₁.k < c.indices.size, byte (inputOf c.input) c.indices[σ₁.k] = 0x2c)
    (hres : Result (inputOf c.input) (step (inputOf c.input) .arrCont σ₁) r)
    (hcont : Continues base c entry r (step (inputOf c.input) .arrCont σ₁)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have halign := hinv.sp_aligned
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ₁.k := hok.k_pos
  have hkn : σ₁.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hrun : s.status = .Running := by simpa using hinv.running
  have hsp : s.sp = entry.sp - 432#64 := by simpa using hinv.sp
  have hR : ∀ r : Reg, (s.setPC (base + Stage2Labels.array_continue)).readReg64 r = s.readReg64 r :=
    fun r => by simp
  have h2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ₁.k) := by rw [← hR]; exact hinv.x2
  have h29 : s.readReg64 .x29 = BitVec.ofNat 64 σ₁.count := by rw [← hR]; exact hinv.x29
  have h0 : s.readReg64 .x0 = c.buf := by rw [← hR]; exact hinv.x0
  have h7 : s.readReg64 .x7 = c.tables := by rw [← hR]; exact hinv.x7
  have h3 : s.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size) := by
    rw [← hR]; exact hinv.x3
  have hj1 : σ₁.k + 1 < c.indices.size + 8 := by omega
  have hp1 : (idxFinal c (σ₁.k + 1)).toNat < c.input.size := by
    rw [idxFinal_toNat c hwf _ hn0]
    have hlt' := (index_facts c.input).2
    split
    · rename_i h; exact hlt' _ h
    · exact hlt' 0 hn0
  have hx9 : BitVec.zeroExtend 64 (idxFinal c (σ₁.k + 1)) =
      BitVec.ofNat 64 (idxFinal c (σ₁.k + 1)).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  have hidx : c.idx + BitVec.ofNat 64 (4 * σ₁.k) + 4#64 =
      c.idx + BitVec.ofNat 64 (4 * (σ₁.k + 1)) := by
    have e : BitVec.ofNat 64 (4 * (σ₁.k + 1)) = BitVec.ofNat 64 (4 * σ₁.k) + 4#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e, BitVec.add_assoc]
  have h8 : BitVec.zeroExtend 64 (8#12) = 8#64 := by decide
  have hidx2 : c.idx + BitVec.ofNat 64 (4 * σ₁.k) + 8#64 =
      c.idx + BitVec.ofNat 64 (4 * (σ₁.k + 2)) := by
    have e : BitVec.ofNat 64 (4 * (σ₁.k + 2)) = BitVec.ofNat 64 (4 * σ₁.k) + 8#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e, BitVec.add_assoc]
  have hload := load_idx base c entry d (σ₁.k + 1) hj1
  rw [← hidx] at hload
  unfold Run
  wp_step
  simp only [BitVec.add_assoc]
  refine step_ldr32_off (by simp) (by simp [hrun]) hf1 (by regs_simp [h2]) hload rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine step_ldrb_reg (by simp) (by simp [hrun]) hf3 (by regs_simp [h0]) (by regs_simp [])
    (load_input base c entry d _ hp1) rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine dispatch_arr_spec base c entry d _ (k + 16#64)
    (byte (inputOf c.input) (idxFinal c (σ₁.k + 1)).toNat).toBitVec (by simp) (by simp [hrun]) hf4
    (by simpa [BitVec.add_assoc] using hf5) (by simpa [BitVec.add_assoc] using hf6)
    (by regs_simp [h7]) (by regs_simp []) (by simp [hsp]) halign ?_
  intro s4 hpc4 hkeep4
  obtain ⟨hrun4, hsp4, hr4, hv4⟩ := hkeep4
  have hk4 : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10, .x11, .x12, .x29] →
      s4.readReg64 r = (s.setPC (base + Stage2Labels.array_continue)).readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a2, a9, a10, a11, a12, a29⟩ := hr
    rw [hr4 r (by simp [a11, a12])]
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a2,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a9, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a29]
  have h42 : s4.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ₁.k + 2)) := by
    rw [hr4 .x2 (by simp)]; regs_simp []
  have h49 : s4.readReg64 .x9 = BitVec.ofNat 64 (idxFinal c (σ₁.k + 1)).toNat := by
    rw [hr4 .x9 (by simp)]; regs_simp [hx9]
  have h410 : s4.readReg64 .x10 =
      (byte (inputOf c.input) (idxFinal c (σ₁.k + 1)).toNat).toBitVec.zeroExtend 64 := by
    rw [hr4 .x10 (by simp)]; regs_simp []
  have h429 : s4.readReg64 .x29 = BitVec.ofNat 64 (σ₁.count + 1) := by
    rw [hr4 .x29 (by simp)]; regs_simp [h29]
    apply BitVec.eq_of_toNat_eq; simp
  have hsp4' : s4.sp = (s.setPC (base + Stage2Labels.array_continue)).sp := by rw [hsp4]; simp
  have hv4' : ∀ i, s4.readVReg128 i = (s.setPC (base + Stage2Labels.array_continue)).readVReg128 i := by
    intro i; rw [hv4]; simp
  clear hr4 hsp4 hv4
  by_cases hlt2 : σ₁.k + 1 < c.indices.size
  · -- another element: the model reads the comma, then the element
    have hlt : σ₁.k < c.indices.size := by omega
    have hpk1 : (idxFinal c (σ₁.k + 1)).toNat = c.indices[σ₁.k + 1] := by
      rw [idxFinal_toNat c hwf _ hn0]
      simp only [hlt2, ite_true, Array.getD]
      rfl
    rw [hpk1] at h49 h410 hpc4
    have hstep : step (inputOf c.input) .arrCont σ₁ =
        .next (.arrValue c.indices[σ₁.k + 1]) { σ₁ with k := σ₁.k + 1 + 1, count := σ₁.count + 1 } := by
      have hnext2 := next_some (σ := { σ₁ with k := σ₁.k + 1, count := σ₁.count + 1 }) hlt2
      simp only [step, next_some hlt, hcomma hlt]
      simp only [beq_self_eq_true, ite_true]
      rw [hnext2]
    rw [hstep] at hcont
    have hok' : StateOk c (inputOf c.input) (.arrValue c.indices[σ₁.k + 1])
        { σ₁ with k := σ₁.k + 1 + 1, count := σ₁.count + 1 } := by
      have hroom := hok.tape_room
      have hstr := hok.str_room
      simp only [pendingWords, pendingStrBytes] at hroom hstr
      have hm1 := idx_getD_lt c (a := σ₁.k - 1) (b := σ₁.k) (by omega) hlt
      have hm2 := idx_getD_lt c (a := σ₁.k) (b := σ₁.k + 1) (by omega) hlt2
      refine ⟨by simp, by show σ₁.k + 1 + 1 ≤ c.indices.size; omega,
        by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
        by simp; have := hok.count_le; omega, ?_, hok.bs_le,
        bs_first_of hok _ (by simp; omega) (by simp; omega),
        fun p hp => by
          simp only [Ctl.arrValue.injEq, reduceCtorEq, or_false] at hp
          subst hp; show (inputOf c.input).idx.getD (σ₁.k + 1 + 1 - 1) 0 = _
          rw [show σ₁.k + 1 + 1 - 1 = σ₁.k + 1 by omega, idx_getD_eq c hlt2],
        fun _ => (hok.chain (by simp)).mono_k (by simp; omega), fun _ => hok.root_open (by simp)⟩
      simp only [pendingStrBytes, Nat.add_sub_cancel]
      omega
    refine hcont _ _ d _ (Reach.here _ _) ?_
    refine inv_transfer hinv hok' ?_ hrun4 hsp4' ?_ hv4' h42 h429 ?_ rfl rfl rfl rfl rfl
    · rw [hpc4]; simp [ctlPC, classAt]
    · intro r hr
      exact hk4 r (by
        intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h | h <;> simp [h])
    · intro p hp
      simp only [Ctl.arrValue.injEq, reduceCtorEq, or_false] at hp
      subst hp
      exact ⟨h49, h410⟩
  · -- no further entry: the model fails, the kernel reads a sentinel
    have hstep : step (inputOf c.input) .arrCont σ₁ = .fail := by
      by_cases hlt : σ₁.k < c.indices.size
      · have hnext2 := next_none (σ := { σ₁ with k := σ₁.k + 1, count := σ₁.count + 1 }) hlt2
        simp only [step, next_some hlt, hcomma hlt]
        simp only [beq_self_eq_true, ite_true]
        rw [hnext2]
      · simp only [step, next_none hlt]
    rw [hstep] at hres
    rw [result_fail hres]
    have hpk1 : (idxFinal c (σ₁.k + 1)).toNat = c.indices[0] := by
      rw [idxFinal_toNat c hwf _ hn0]
      simp only [hlt2, ite_false, Array.getD, dif_pos hn0]
      rfl
    rw [hpk1] at hpc4
    have hroot := hok.root_open (by simp)
    rw [idx_getD_eq c hn0] at hroot
    refine sentinel_open_fail base c entry d s4 _ (σ₁.k + 2) hwf hroot (by simpa using hpc4) hrun4
      (by rw [hsp4']; exact hinv.sp) halign (by rw [hk4 .x18 (by simp)]; exact hinv.x18)
      (fun i h1 h2 => by rw [hv4']; exact hinv.vregs i h1 h2) hinv.sized h42
      (by rw [hk4 .x3 (by simp)]; exact hinv.x3) (by omega) (by omega)

/-! ## The tail of `LIT4` / `LIT_FALSE` in an array -/

theorem result_next {inp : Input} {ctl : Ctl} {σ : S} {r : Option (Array UInt64 × Array UInt8)}
    (h : Result inp (.next ctl σ) r) : Result inp (step inp ctl σ) r := by
  cases h; assumption

/-- `Inv` survives a stretch of code that writes only scratch registers and flags. -/
theorem inv_frame {base : BitVec 64} {c : Call} {entry : State} {ctl : Ctl} {σ : S} {d : Data}
    {s s' : State} (hinv : Inv base c entry ctl σ d s)
    (hpc : s'.pc = s.pc) (hrun : s'.status = .Running) (hsp : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x11, .x12, .x13, .x14, .x15] → s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) :
    Inv base c entry ctl σ d s' := by
  refine inv_transfer hinv hinv.ok (hpc.trans hinv.pc) hrun hsp ?_ hv
    ((hregs .x2 (by simp)).trans hinv.x2) ((hregs .x29 (by simp)).trans hinv.x29) ?_
    rfl rfl rfl rfl rfl
  · intro r hr
    exact hregs r (by
      intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h <;> simp [h])
  · intro p hp
    rw [hregs .x9 (by simp), hregs .x10 (by simp)]
    exact hinv.x9 p hp

/-- The model's facts about a literal-shaped run of scalar bytes at `p = idx[σ.k - 1]` whose
    bytes the kernel matched (input or padding). -/
structure LitFacts (c : Call) (σ₁ : S) (p : Nat) (lit : List UInt8) : Prop where
  /-- If the run reaches the end of the input, the index entry `σ₁.k - 1` was the last one. -/
  last : c.input.size ≤ p + lit.length → σ₁.k = c.indices.size
  /-- Otherwise the literal is spelled out in the input. -/
  spells : p + lit.length < c.input.size →
    SimdJson.Model.Stage2.spells (inputOf c.input) p lit = true
  /-- ... and if a structural character follows it, that is the next index entry. -/
  next : p + lit.length < c.input.size →
    SimdJson.Model.Stage2.isStructural (byte (inputOf c.input) (p + lit.length)) = true →
    ∀ h : σ₁.k < c.indices.size, c.indices[σ₁.k] = p + lit.length

theorem lit_facts (c : Call) (σ₁ : S) (p : Nat) (lit : List UInt8)
    (hk1 : 1 ≤ σ₁.k) (hkn : σ₁.k ≤ c.indices.size) (hL : 0 < lit.length)
    (hp : (inputOf c.input).idx.getD (σ₁.k - 1) 0 = p)
    (hlit : ∀ i, i < lit.length → SimdJson.Model.Stage2.isScalarByte (lit.getD i 0) = true)
    (hmatch : ∀ i, i < lit.length → padByte c (p + i) = (lit.getD i 0).toBitVec) :
    LitFacts c σ₁ p lit := by
  have hj : σ₁.k - 1 < c.indices.size := by omega
  have hpj : c.indices[σ₁.k - 1] = p := by rw [← hp, idx_getD_eq c hj]
  -- every input byte of the run is the literal's
  have hbyte : ∀ i, i < lit.length → p + i < c.input.size →
      byte (inputOf c.input) (p + i) = lit.getD i 0 := by
    intro i hi hin
    have := hmatch i hi
    rw [padByte_lt c hin] at this
    exact UInt8.toBitVec_inj.mp this
  have hrun : ∀ t, t ≤ p + lit.length → ∀ i, c.indices[σ₁.k - 1] ≤ i → i < t → i < c.input.size →
      SimdJson.Model.Stage2.isScalarByte (c.input.data.getD i 0) = true := by
    intro t ht i hi1 hi2 hi3
    rw [hpj] at hi1
    have e := hbyte (i - p) (by omega) (by omega)
    rw [show p + (i - p) = i by omega] at e
    have e' : c.input.data.getD i 0 = byte (inputOf c.input) i := rfl
    rw [e', e]
    exact hlit _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro hend
    refine Nat.le_antisymm hkn (Nat.not_lt.mp fun hlt => ?_)
    have h := SimdJson.Model.Stage2.index_scalar_run c.input (σ₁.k - 1) hj c.input.size
      (Nat.le_refl _) (fun i h1 h2 => hrun c.input.size hend i h1 h2 h2)
      (by show σ₁.k - 1 + 1 < c.indices.size; omega)
    have h2 := (index_facts c.input).2 σ₁.k hlt
    simp only [show σ₁.k - 1 + 1 = σ₁.k by omega] at h
    exact absurd h (Nat.not_le.mpr h2)
  · intro hin
    simp only [SimdJson.Model.Stage2.spells, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, beq_iff_eq]
    have hsz : (inputOf c.input).bytes.size = c.input.size := rfl
    exact ⟨by omega, fun i hi => hbyte i hi (by omega)⟩
  · intro hin hst hlt
    have h := SimdJson.Model.Stage2.index_after_scalar c.input (σ₁.k - 1) hj (p + lit.length)
      (by rw [show (stage1IndexGlobal c.input).indices[σ₁.k - 1] = c.indices[σ₁.k - 1] from rfl,
        hpj]; omega) hin
      (fun i h1 h2 => hrun _ (Nat.le_refl _) i h1 h2 (by omega)) hst
    obtain ⟨_, h⟩ := h
    simp only [show σ₁.k - 1 + 1 = σ₁.k by omega] at h
    exact h

/-- **The tail of `LIT4` / `LIT_FALSE` in an array** at the site `base + k`
    (`cmp w15, #','; b.ne 1f; ARR_COMMA_VALUE; 1: ldrb w14, [x25, x15]; cbz w14, .Lfail;
    b .Larray_continue`), after the literal's tape word was written (model state `σ₁`). `w15` is
    the byte after the literal as the kernel read it (input or padding), and the kernel has
    matched the literal's bytes. The model's step for the literal is `.next .arrCont σ₁` when it
    is spelled out and terminated in the input, `.fail` otherwise. -/
theorem lit_tail_spec (base : BitVec 64) (c : Call) (entry : State) (σ₁ : S) (d : Data)
    (s : State) (r : Option (Array UInt64 × Array UInt8)) (k o1 o2 : BitVec 64) (p : Nat)
    (lit : List UInt8) (hwf : c.WellFormed)
    (hpc : s.pc = base + k)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 15#5) 44#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.bCond .NE 32#64))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.addSubImm .W64 .ADD (.gpr 29#5) (.gpr 29#5) 1#12 false))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 2#5) 4#64)))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 8#12 false))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 7#5) (.gpr 10#5) .UXTX 0)))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.ldr .W64 .X64 false (.gpr 12#5) (.RegOffset .sp (.gpr 11#5) .UXTX 3)))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) = some (.br (.gpr 12#5)))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 25#5) (.gpr 15#5) .UXTX 0)))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) = some (.cbz .W32 false (.gpr 14#5) o1))
    (hf11 : (machineCode base).fetch (base + (k + 44#64)) = some (.b o2))
    (ho1 : base + (k + 40#64) + o1 = base + Stage2Labels.fail)
    (ho2 : base + (k + 44#64) + o2 = base + Stage2Labels.array_continue)
    (hinv : Inv base c entry .arrCont σ₁ d (s.setPC (base + Stage2Labels.array_continue)))
    (hL : 0 < lit.length)
    (hp : (inputOf c.input).idx.getD (σ₁.k - 1) 0 = p)
    (hlit : ∀ i, i < lit.length → SimdJson.Model.Stage2.isScalarByte (lit.getD i 0) = true)
    (hmatch : ∀ i, i < lit.length → padByte c (p + i) = (lit.getD i 0).toBitVec)
    (hx15 : s.readReg64 .x15 = (padByte c (p + lit.length)).zeroExtend 64)
    (hres : Result (inputOf c.input)
      (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
        then .next .arrCont σ₁ else .fail) r)
    (hcont : Continues base c entry r
      (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
        then .next .arrCont σ₁ else .fail)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hok := hinv.ok
  have hF := lit_facts c σ₁ p lit hok.k_pos hok.k_le hL hp hlit hmatch
  have hrun : s.status = .Running := by simpa using hinv.running
  have hsz : (inputOf c.input).bytes.size = c.input.size := rfl
  generalize hδ : padByte c (p + lit.length) = δ at hx15
  -- the model's outcome when the literal runs into the end of the input
  have hO_end : c.input.size ≤ p + lit.length →
      (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
        then Outcome.next .arrCont σ₁ else .fail) = .fail := by
    intro h
    have : SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length) = false := by
      simp [SimdJson.Model.Stage2.terminatedAt, hsz]; omega
    simp [this]
  -- the model's outcome inside the input: the terminator decides
  have hO_in : p + lit.length < c.input.size →
      (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
        then Outcome.next .arrCont σ₁ else .fail) =
      (if Stage2Tables.terminator δ.toNat = 1 then .next .arrCont σ₁ else .fail) := by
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
  · -- `,`: `ARR_COMMA_VALUE`
    have hc1 : ¬ ((BitVec.zeroExtend 32 δ != 44#32) = true) := by subst hc; decide
    rw [if_neg hc1]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hinv' : Inv base c entry .arrCont σ₁ d
        ((((s.setPState (subsPState32 (BitVec.zeroExtend 32 δ) 44#32)).setPC
          (base + (k + 8#64)))).setPC (base + Stage2Labels.array_continue)) :=
      inv_frame hinv (by simp) (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)
    by_cases hend : c.input.size ≤ p + lit.length
    · have hlast := hF.last hend
      have hstep : step (inputOf c.input) .arrCont σ₁ = .fail := by
        simp only [step, next_none (c := c) (σ := σ₁) (by omega)]
      rw [hO_end hend] at hres
      rw [result_fail hres] at hcont ⊢
      refine arr_comma_value_spec base c entry σ₁ d _ none (k + 8#64) hwf (by simp) hf2
        (by simpa [BitVec.add_assoc] using hf3) (by simpa [BitVec.add_assoc] using hf4)
        (by simpa [BitVec.add_assoc] using hf5) (by simpa [BitVec.add_assoc] using hf6)
        (by simpa [BitVec.add_assoc] using hf7) (by simpa [BitVec.add_assoc] using hf8) hinv'
        (fun h => absurd h (by omega)) (by rw [hstep]; exact Result.fail) ?_
      intro ctl' σ' d' s' hreach
      rw [hstep] at hreach
      cases hreach
    · have hin : p + lit.length < c.input.size := by omega
      have hb : byte (inputOf c.input) (p + lit.length) = 0x2c := by
        apply UInt8.toBitVec_inj.mp
        rw [← padByte_lt c hin, hδ, hc]; rfl
      have hO : (if SimdJson.Model.Stage2.spells (inputOf c.input) p lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p + lit.length)
          then Outcome.next .arrCont σ₁ else .fail) = .next .arrCont σ₁ := by
        rw [hO_in hin, hc]; rfl
      rw [hO] at hres hcont
      refine arr_comma_value_spec base c entry σ₁ d _ r (k + 8#64) hwf (by simp) hf2
        (by simpa [BitVec.add_assoc] using hf3) (by simpa [BitVec.add_assoc] using hf4)
        (by simpa [BitVec.add_assoc] using hf5) (by simpa [BitVec.add_assoc] using hf6)
        (by simpa [BitVec.add_assoc] using hf7) (by simpa [BitVec.add_assoc] using hf8) hinv'
        ?_ (result_next hres) (fun ctl' σ' d' s' hr hi => hcont _ _ _ _ (Reach.later hr) hi)
      intro h
      rw [hF.next hin (by rw [hb]; rfl) h, hb]
  · have hc1 : (BitVec.zeroExtend 32 δ != 44#32) = true := by simp; bv_decide
    rw [if_pos hc1]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hR : ∀ r : Reg, (s.setPC (base + Stage2Labels.array_continue)).readReg64 r = s.readReg64 r :=
      fun r => by simp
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
          (base + Stage2Labels.array_continue))) hinv (by simp) (by simp [hrun]) (by simp)
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
          simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.1]) (fun i => by simp)
      by_cases hend : c.input.size ≤ p + lit.length
      · rw [hO_end hend] at hres
        rw [result_fail hres]
        exact arr_cont_limit hwf hinv5 (hF.last hend)
      · rw [hO_in (by omega), ht] at hcont
        exact hcont _ _ _ _ (Reach.here _ _) hinv5

/-! ## A literal's handler after its tape word is written -/

/-- The model's step on a literal in an array. -/
theorem value_lit (inp : Input) (σ : S) (p ctx : Nat) (cont : Ctl) (tag : UInt8)
    (lit : List UInt8)
    (hlit : SimdJson.Model.Stage2.literalOf (Stage2Tables.valueClass (byte inp p).toNat) =
      some (tag, lit)) :
    SimdJson.Model.Stage2.value inp σ p ctx cont =
      if SimdJson.Model.Stage2.spells inp p lit &&
          SimdJson.Model.Stage2.terminatedAt inp (p + lit.length)
        then .next cont { σ with tape := σ.tape.push (Tape.word tag 0) } else .fail := by
  generalize hcls : Stage2Tables.valueClass (byte inp p).toNat = cls at hlit
  have h3 : cls = 3 ∨ cls = 4 ∨ cls = 5 := by
    unfold SimdJson.Model.Stage2.literalOf at hlit
    split at hlit
    · omega
    · split at hlit
      · omega
      · split at hlit
        · omega
        · cases hlit
  have e : SimdJson.Model.Stage2.value inp σ p ctx cont =
      match SimdJson.Model.Stage2.literalOf cls with
      | none => .fail
      | some (tag, lit) =>
        if SimdJson.Model.Stage2.spells inp p lit &&
            SimdJson.Model.Stage2.terminatedAt inp (p + lit.length) then
          .next cont { σ with tape := σ.tape.push (Tape.word tag 0) }
        else .fail := by
    simp only [SimdJson.Model.Stage2.value, hcls]
    rcases h3 with h | h | h <;> subst h <;> rfl
  rw [e, hlit]

/-- **`Inv` after a scalar's one tape word**: from `Inv` at the scalar's value, the machine state
    `s'` (which wrote the word to tape cell `σ.tape.size` and advanced `x4`, touching only scratch
    registers otherwise) is at `.arrCont` with the word pushed. -/
theorem inv_push1 {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data} {p0 : Nat}
    {s s' : State} (w : UInt64)
    (hinv : Inv base c entry (.arrValue p0) σ d s)
    (hpc' : s'.pc = base + Stage2Labels.array_continue) (hrun' : s'.status = .Running)
    (hsp' : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i)
    (hx4 : s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1))) :
    Inv base c entry .arrCont { σ with tape := σ.tape.push w }
      { d with tape := u64Set d.tape σ.tape.size w.toBitVec } s' := by
  have hok := hinv.ok
  have k : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      s'.readReg64 r = s.readReg64 r := hregs
  have hroom := hok.tape_room
  have hstr := hok.str_room
  simp only [pendingWords, pendingStrBytes] at hroom hstr
  have hok' : StateOk c (inputOf c.input) .arrCont { σ with tape := σ.tape.push w } :=
    ⟨hok.k_pos, hok.k_le, by simp [pendingWords]; omega, by simp, by simp; have := hok.scope_lt; omega,
      hok.count_le,
      by show σ.str.size + 0 ≤ 3 * ((inputOf c.input).idx.getD (σ.k - 1) 0 + 1); omega, hok.bs_le, hok.bs_first,
      fun p hp => by simp at hp, fun _ => (hok.chain (by simp)).push w,
      fun _ => hok.root_open (by simp)⟩
  refine
    { ok := hok',
      sized := ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩,
      pc := by rw [hpc']; rfl, running := hrun', sp := hsp'.trans hinv.sp,
      sp_aligned := hinv.sp_aligned,
      x18 := (k .x18 (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (hv i).trans (hinv.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hinv.x0, x1 := (k .x1 (by simp)).trans hinv.x1,
      x2 := (k .x2 (by simp)).trans hinv.x2, x3 := (k .x3 (by simp)).trans hinv.x3,
      x4 := by rw [hx4]; simp,
      x5 := (k .x5 (by simp)).trans hinv.x5,
      x6 := (k .x6 (by simp)).trans hinv.x6, x7 := (k .x7 (by simp)).trans hinv.x7,
      x16 := (k .x16 (by simp)).trans hinv.x16,
      x17 := (k .x17 (by simp)).trans hinv.x17, x28 := (k .x28 (by simp)).trans hinv.x28,
      x8 := by rw [k .x8 (by simp)]; exact hinv.x8,
      x29 := (k .x29 (by simp)).trans hinv.x29,
      v25 := by rw [hv]; exact hinv.v25,
      x9 := fun p hp => by simp at hp,
      x19 := (k .x19 (by simp)).trans hinv.x19, x20 := (k .x20 (by simp)).trans hinv.x20,
      x21 := (k .x21 (by simp)).trans hinv.x21, x22 := (k .x22 (by simp)).trans hinv.x22,
      x23 := (k .x23 (by simp)).trans hinv.x23, x24 := (k .x24 (by simp)).trans hinv.x24,
      x25 := (k .x25 (by simp)).trans hinv.x25, x26 := (k .x26 (by simp)).trans hinv.x26,
      x27 := (k .x27 (by simp)).trans hinv.x27,
      v16 := (hv _).trans hinv.v16, v17 := (hv _).trans hinv.v17, v18 := (hv _).trans hinv.v18,
      v19 := (hv _).trans hinv.v19, v20 := (hv _).trans hinv.v20, v21 := (hv _).trans hinv.v21,
      v22 := (hv _).trans hinv.v22, v23 := (hv _).trans hinv.v23, v24 := (hv _).trans hinv.v24,
      tape := ?_,
      str := hinv.str }
  intro i hi h1
  simp only [Array.size_push] at hi
  simp only [u64Set]
  by_cases he : i = σ.tape.size
  · subst he; simp
  · rw [if_neg he, Array.getElem_push_lt (by omega)]
    exact hinv.tape i (by omega) h1

/-- **A literal in an array, from its tape store on**: the handler started in state `s₀` at
    `.arrValue p0`, matched the literal's bytes, wrote its tape word to cell `σ.tape.size`, and is
    now at the tail site `base + k` (see `lit_tail_spec`) with `w15` the byte after the literal. -/
theorem lit_after_store (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ s : State) (r : Option (Array UInt64 × Array UInt8)) (k o1 o2 : BitVec 64) (p0 : Nat)
    (tag : UInt8) (lit : List UInt8) (hwf : c.WellFormed)
    (hinv : Inv base c entry (.arrValue p0) σ d s₀)
    (hlitof : SimdJson.Model.Stage2.literalOf (classAt (inputOf c.input) p0) = some (tag, lit))
    (hL : 0 < lit.length)
    (hscal : ∀ i, i < lit.length → SimdJson.Model.Stage2.isScalarByte (lit.getD i 0) = true)
    (hmatch : ∀ i, i < lit.length → padByte c (p0 + i) = (lit.getD i 0).toBitVec)
    (hpc : s.pc = base + k) (hrun : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      s.readReg64 r = s₀.readReg64 r)
    (hv : ∀ i : BitVec 5, s.readVReg128 i = s₀.readVReg128 i)
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 1)))
    (hx15 : s.readReg64 .x15 = (padByte c (p0 + lit.length)).zeroExtend 64)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 15#5) 44#12 false))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.bCond .NE 32#64))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.addSubImm .W64 .ADD (.gpr 29#5) (.gpr 29#5) 1#12 false))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 2#5) 4#64)))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 8#12 false))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 7#5) (.gpr 10#5) .UXTX 0)))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.ldr .W64 .X64 false (.gpr 12#5) (.RegOffset .sp (.gpr 11#5) .UXTX 3)))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) = some (.br (.gpr 12#5)))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.ldr .W32 .B8 false (.gpr 14#5) (.RegOffset (.gpr 25#5) (.gpr 15#5) .UXTX 0)))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) = some (.cbz .W32 false (.gpr 14#5) o1))
    (hf11 : (machineCode base).fetch (base + (k + 44#64)) = some (.b o2))
    (ho1 : base + (k + 40#64) + o1 = base + Stage2Labels.fail)
    (ho2 : base + (k + 44#64) + o2 = base + Stage2Labels.array_continue)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.arrValue p0) σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) (.arrValue p0) σ)) :
    Run base c entry r s
      (LiveMemory base c entry { d with tape := u64Set d.tape σ.tape.size (Tape.word tag 0).toBitVec }) := by
  have hstep : step (inputOf c.input) (.arrValue p0) σ =
      if SimdJson.Model.Stage2.spells (inputOf c.input) p0 lit &&
          SimdJson.Model.Stage2.terminatedAt (inputOf c.input) (p0 + lit.length)
        then .next .arrCont { σ with tape := σ.tape.push (Tape.word tag 0) } else .fail :=
    value_lit _ _ _ _ _ _ _ hlitof
  rw [hstep] at hres hcont
  have hinv' := inv_push1 (s' := s.setPC (base + Stage2Labels.array_continue)) (Tape.word tag 0)
    hinv (by simp) (by simp [hrun]) (by simp [hsp]) (fun r hr => by simp [hregs r hr])
    (fun i => by simp [hv]) (by simp [hx4])
  exact lit_tail_spec base c entry _ _ s r k o1 o2 p0 lit hwf hpc hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7
    hf8 hf9 hf10 hf11 ho1 ho2 hinv' hL (hinv.ok.value_at p0 (Or.inl rfl)) hscal hmatch hx15 hres
    hcont

/-! ## `.La_true`, `.La_null`, `.La_false` -/

/-- A literal the kernel did not match (input or padding) is not spelled out in the input. -/
theorem spells_false (c : Call) (p : Nat) (lit : List UInt8) (i : Nat) (hi : i < lit.length)
    (hne : padByte c (p + i) ≠ (lit.getD i 0).toBitVec) :
    SimdJson.Model.Stage2.spells (inputOf c.input) p lit = false := by
  have hsz : (inputOf c.input).bytes.size = c.input.size := rfl
  apply Bool.eq_false_iff.mpr
  intro hs
  simp only [SimdJson.Model.Stage2.spells, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, beq_iff_eq, hsz] at hs
  apply hne
  rw [padByte_lt c (by omega), hs.2 i hi]

/-- The model fails on a literal the kernel did not match. -/
theorem lit_mismatch_fail (c : Call) (σ : S) (p0 : Nat) (tag : UInt8) (lit : List UInt8)
    (r : Option (Array UInt64 × Array UInt8))
    (hlitof : SimdJson.Model.Stage2.literalOf (classAt (inputOf c.input) p0) = some (tag, lit))
    (i : Nat) (hi : i < lit.length) (hne : padByte c (p0 + i) ≠ (lit.getD i 0).toBitVec)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.arrValue p0) σ) r) : r = none := by
  have hstep : step (inputOf c.input) (.arrValue p0) σ = .fail := by
    show SimdJson.Model.Stage2.value _ _ _ _ _ = _
    rw [value_lit _ _ _ _ _ _ _ hlitof, spells_false c p0 lit i hi hne]
    rfl
  rw [hstep] at hres
  exact result_fail hres

theorem arr_true (base : BitVec 64) (c : Call) (entry : State) (p0 : Nat) (σ : S) (d : Data)
    (s : State) (r : Option (Array UInt64 × Array UInt8)) (hwf : c.WellFormed)
    (hcls : classAt (inputOf c.input) p0 = 3)
    (hinv : Inv base c entry (.arrValue p0) σ d s)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.arrValue p0) σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) (.arrValue p0) σ)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hroom := hok.tape_room
  have hcap := hwf.tape_has_room
  simp only [pendingWords] at hroom
  have hm : σ.tape.size < c.tapeCap := by omega
  have hp0 : (inputOf c.input).idx.getD (σ.k - 1) 0 = p0 := hok.value_at p0 (Or.inl rfl)
  have hp0lt : p0 < c.input.size := by
    rw [← hp0, idx_getD_eq c (by omega)]; exact (index_facts c.input).2 _ _
  have hpc : s.pc = base + 0x8ec#64 := by
    rw [hinv.pc]; simp only [ctlPC, arrHandler]; rw [hcls]; rfl
  have h9 := (hinv.x9 p0 (Or.inl rfl)).1
  have h0 := hinv.x0
  have h4 := hinv.x4
  have hrun := hinv.running
  have hf0 := stage2_fetch base arrlit_decode_0x8ec
  have hf1 := stage2_fetch base arrlit_decode_0x8f0
  have hf2 := stage2_fetch base arrlit_decode_0x8f4
  have hf3 := stage2_fetch base arrlit_decode_0x8f8
  have hf4 := stage2_fetch base arrlit_decode_0x8fc
  have hf5 := stage2_fetch base arrlit_decode_0x900
  have hf6 := stage2_fetch base arrlit_decode_0x904
  have hf7 := stage2_fetch base arrlit_decode_0x908
  have hf8 := stage2_fetch base arrlit_decode_0x90c
  have hload := load_input64 base c entry d p0 hwf (by omega)
  generalize hb0 : padByte c p0 = b0 at hload
  generalize hb1 : padByte c (p0 + 1) = b1 at hload
  generalize hb2 : padByte c (p0 + 2) = b2 at hload
  generalize hb3 : padByte c (p0 + 3) = b3 at hload
  generalize hb4 : padByte c (p0 + 4) = b4 at hload
  generalize hb5 : padByte c (p0 + 5) = b5 at hload
  generalize hb6 : padByte c (p0 + 6) = b6 at hload
  generalize hb7 : padByte c (p0 + 7) = b7 at hload
  rw [live_tape1_split base c entry d σ.tape.size hm] at hload ⊢
  rw [← BitVec.add_zero (c.buf + BitVec.ofNat 64 p0)] at hload
  unfold Run
  wp_step
  refine step_ldr64_off (k := 2288#64) (by simp) (by simp [hrun]) hf1 (by regs_simp []) hload rfl ?_
  sym_block
  wp_step
  have hlitof : SimdJson.Model.Stage2.literalOf (classAt (inputOf c.input) p0) =
      some (Tape.tagTrue, [0x74, 0x72, 0x75, 0x65]) := by
    rw [hcls]; rfl
  have hsp := hinv.sp
  have h18 := hinv.x18
  by_cases hmt : (BitVec.truncate 32 (pack64 b0 b1 b2 b3 b4 b5 b6 b7) != 1702195828#32) = true
  · -- mismatch: `.Lfail`
    rw [if_pos hmt]
    have hne : b0 ≠ 0x74#8 ∨ b1 ≠ 0x72#8 ∨ b2 ≠ 0x75#8 ∨ b3 ≠ 0x65#8 := by
      simp only [pack64] at hmt; bv_decide
    have hr : r = none := by
      rcases hne with h | h | h | h
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 0 (by decide) (by rw [Nat.add_zero, hb0]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 1 (by decide) (by rw [hb1]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 2 (by decide) (by rw [hb2]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 3 (by decide) (by rw [hb3]; exact h) hres
    subst hr
    rw [← live_tape1_split base c entry d σ.tape.size hm]
    exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp]) hinv.sp_aligned
      (by simp [h18]) (fun i h1 h2 => by simpa using hinv.vregs i h1 h2) hinv.sized
  · rw [if_neg hmt]
    wp_step
    wp_step
    wp_step
    have hw : (Tape.word Tape.tagTrue 0).toBitVec = 8358680908399640576#64 := by decide
    rw [← hw, live_tape1_join base c entry d σ.tape.size hm]
    have hm4 : b0 = 0x74#8 ∧ b1 = 0x72#8 ∧ b2 = 0x75#8 ∧ b3 = 0x65#8 := by
      simp only [pack64, bne_iff_ne, ne_eq, Decidable.not_not] at hmt; bv_decide
    have hf9 := stage2_fetch base arrlit_decode_0x910
    have hf10 := stage2_fetch base arrlit_decode_0x914
    have hf11 := stage2_fetch base arrlit_decode_0x918
    have hf12 := stage2_fetch base arrlit_decode_0x91c
    have hf13 := stage2_fetch base arrlit_decode_0x920
    have hf14 := stage2_fetch base arrlit_decode_0x924
    have hf15 := stage2_fetch base arrlit_decode_0x928
    have hf16 := stage2_fetch base arrlit_decode_0x92c
    have hf17 := stage2_fetch base arrlit_decode_0x930
    have hf18 := stage2_fetch base arrlit_decode_0x934
    have hf19 := stage2_fetch base arrlit_decode_0x938
    have hf20 := stage2_fetch base arrlit_decode_0x93c
    refine lit_after_store base c entry σ d s _ r 0x910#64 4252#64 180#64 p0 Tape.tagTrue
      [0x74, 0x72, 0x75, 0x65] hwf hinv hlitof (by decide) (by decide) ?_ (by simp) (by simp [hrun])
      (by simp) ?_ (fun i => by simp) (by regs_simp [h4]; exact tape_next _ _) ?_ hf9 hf10 hf11 hf12
      hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 (by rw [BitVec.add_assoc]; rfl)
      (by rw [BitVec.add_assoc]; rfl) hres hcont
    · intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by simp at hi; omega) with rfl | rfl | rfl | rfl
      · simp [hb0, hm4.1]
      · simp [hb1, hm4.2.1]
      · simp [hb2, hm4.2.2.1]
      · simp [hb3, hm4.2.2.2]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a4, a9, a10, a11, a12, a13, a14, a15⟩ := hr
      simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
        Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15]
    · regs_simp []
      rw [show p0 + ([0x74, 0x72, 0x75, 0x65] : List UInt8).length = p0 + 4 from rfl, hb4]
      simp only [pack64]
      bv_decide

theorem arr_false (base : BitVec 64) (c : Call) (entry : State) (p0 : Nat) (σ : S) (d : Data)
    (s : State) (r : Option (Array UInt64 × Array UInt8)) (hwf : c.WellFormed)
    (hcls : classAt (inputOf c.input) p0 = 4)
    (hinv : Inv base c entry (.arrValue p0) σ d s)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.arrValue p0) σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) (.arrValue p0) σ)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hroom := hok.tape_room
  have hcap := hwf.tape_has_room
  simp only [pendingWords] at hroom
  have hm : σ.tape.size < c.tapeCap := by omega
  have hp0 : (inputOf c.input).idx.getD (σ.k - 1) 0 = p0 := hok.value_at p0 (Or.inl rfl)
  have hp0lt : p0 < c.input.size := by
    rw [← hp0, idx_getD_eq c (by omega)]; exact (index_facts c.input).2 _ _
  have hpc : s.pc = base + 0x994#64 := by
    rw [hinv.pc]; simp only [ctlPC, arrHandler]; rw [hcls]; rfl
  have h9 := (hinv.x9 p0 (Or.inl rfl)).1
  have h0 := hinv.x0
  have h4 := hinv.x4
  have hrun := hinv.running
  have hf0 := stage2_fetch base arrlit_decode_0x994
  have hf1 := stage2_fetch base arrlit_decode_0x998
  have hf2 := stage2_fetch base arrlit_decode_0x99c
  have hf3 := stage2_fetch base arrlit_decode_0x9a0
  have hf4 := stage2_fetch base arrlit_decode_0x9a4
  have hf5 := stage2_fetch base arrlit_decode_0x9a8
  have hf6 := stage2_fetch base arrlit_decode_0x9ac
  have hf7 := stage2_fetch base arrlit_decode_0x9b0
  have hf8 := stage2_fetch base arrlit_decode_0x9b4
  have hf9 := stage2_fetch base arrlit_decode_0x9b8
  have hf10 := stage2_fetch base arrlit_decode_0x9bc
  have hload := load_input64 base c entry d p0 hwf (by omega)
  generalize hb0 : padByte c p0 = b0 at hload
  generalize hb1 : padByte c (p0 + 1) = b1 at hload
  generalize hb2 : padByte c (p0 + 2) = b2 at hload
  generalize hb3 : padByte c (p0 + 3) = b3 at hload
  generalize hb4 : padByte c (p0 + 4) = b4 at hload
  generalize hb5 : padByte c (p0 + 5) = b5 at hload
  generalize hb6 : padByte c (p0 + 6) = b6 at hload
  generalize hb7 : padByte c (p0 + 7) = b7 at hload
  rw [live_tape1_split base c entry d σ.tape.size hm] at hload ⊢
  rw [← BitVec.add_zero (c.buf + BitVec.ofNat 64 p0)] at hload
  unfold Run
  wp_step
  refine step_ldr64_off (k := 2456#64) (by simp) (by simp [hrun]) hf1 (by regs_simp []) hload rfl ?_
  sym_block
  wp_step
  have hlitof : SimdJson.Model.Stage2.literalOf (classAt (inputOf c.input) p0) =
      some (Tape.tagFalse, [0x66, 0x61, 0x6c, 0x73, 0x65]) := by
    rw [hcls]; rfl
  have hsp := hinv.sp
  have h18 := hinv.x18
  by_cases hmt : (pack64 b0 b1 b2 b3 b4 b5 b6 b7 &&& 1099511627775#64 != 435728179558#64) = true
  · -- mismatch: `.Lfail`
    rw [if_pos hmt]
    have hne : b0 ≠ 0x66#8 ∨ b1 ≠ 0x61#8 ∨ b2 ≠ 0x6c#8 ∨ b3 ≠ 0x73#8 ∨ b4 ≠ 0x65#8 := by
      simp only [pack64] at hmt; bv_decide
    have hr : r = none := by
      rcases hne with h | h | h | h | h
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 0 (by decide) (by rw [Nat.add_zero, hb0]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 1 (by decide) (by rw [hb1]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 2 (by decide) (by rw [hb2]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 3 (by decide) (by rw [hb3]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 4 (by decide) (by rw [hb4]; exact h) hres
    subst hr
    rw [← live_tape1_split base c entry d σ.tape.size hm]
    exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp]) hinv.sp_aligned
      (by simp [h18]) (fun i h1 h2 => by simpa using hinv.vregs i h1 h2) hinv.sized
  · rw [if_neg hmt]
    wp_step
    wp_step
    wp_step
    have hw : (Tape.word Tape.tagFalse 0).toBitVec = 7349874591868649472#64 := by decide
    rw [← hw, live_tape1_join base c entry d σ.tape.size hm]
    have hm5 : b0 = 0x66#8 ∧ b1 = 0x61#8 ∧ b2 = 0x6c#8 ∧ b3 = 0x73#8 ∧ b4 = 0x65#8 := by
      simp only [pack64, bne_iff_ne, ne_eq, Decidable.not_not] at hmt; bv_decide
    have hf11 := stage2_fetch base arrlit_decode_0x9c0
    have hf12 := stage2_fetch base arrlit_decode_0x9c4
    have hf13 := stage2_fetch base arrlit_decode_0x9c8
    have hf14 := stage2_fetch base arrlit_decode_0x9cc
    have hf15 := stage2_fetch base arrlit_decode_0x9d0
    have hf16 := stage2_fetch base arrlit_decode_0x9d4
    have hf17 := stage2_fetch base arrlit_decode_0x9d8
    have hf18 := stage2_fetch base arrlit_decode_0x9dc
    have hf19 := stage2_fetch base arrlit_decode_0x9e0
    have hf20 := stage2_fetch base arrlit_decode_0x9e4
    have hf21 := stage2_fetch base arrlit_decode_0x9e8
    have hf22 := stage2_fetch base arrlit_decode_0x9ec
    refine lit_after_store base c entry σ d s _ r 0x9c0#64 4076#64 4#64 p0 Tape.tagFalse
      [0x66, 0x61, 0x6c, 0x73, 0x65] hwf hinv hlitof (by decide) (by decide) ?_ (by simp)
      (by simp [hrun]) (by simp) ?_ (fun i => by simp) (by regs_simp [h4]; exact tape_next _ _) ?_
      hf11 hf12 hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 hf21 hf22 (by rw [BitVec.add_assoc]; rfl)
      (by rw [BitVec.add_assoc]; rfl) hres hcont
    · intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by simp at hi; omega) with
        rfl | rfl | rfl | rfl | rfl
      · simp [hb0, hm5.1]
      · simp [hb1, hm5.2.1]
      · simp [hb2, hm5.2.2.1]
      · simp [hb3, hm5.2.2.2.1]
      · simp [hb4, hm5.2.2.2.2]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a4, a9, a10, a11, a12, a13, a14, a15⟩ := hr
      simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
        Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15]
    · regs_simp []
      rw [show p0 + ([0x66, 0x61, 0x6c, 0x73, 0x65] : List UInt8).length = p0 + 5 from rfl, hb5]
      simp only [pack64]
      bv_decide

theorem arr_null (base : BitVec 64) (c : Call) (entry : State) (p0 : Nat) (σ : S) (d : Data)
    (s : State) (r : Option (Array UInt64 × Array UInt8)) (hwf : c.WellFormed)
    (hcls : classAt (inputOf c.input) p0 = 5)
    (hinv : Inv base c entry (.arrValue p0) σ d s)
    (hres : Result (inputOf c.input) (step (inputOf c.input) (.arrValue p0) σ) r)
    (hcont : Continues base c entry r (step (inputOf c.input) (.arrValue p0) σ)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hroom := hok.tape_room
  have hcap := hwf.tape_has_room
  simp only [pendingWords] at hroom
  have hm : σ.tape.size < c.tapeCap := by omega
  have hp0 : (inputOf c.input).idx.getD (σ.k - 1) 0 = p0 := hok.value_at p0 (Or.inl rfl)
  have hp0lt : p0 < c.input.size := by
    rw [← hp0, idx_getD_eq c (by omega)]; exact (index_facts c.input).2 _ _
  have hpc : s.pc = base + 0x940#64 := by
    rw [hinv.pc]; simp only [ctlPC, arrHandler]; rw [hcls]; rfl
  have h9 := (hinv.x9 p0 (Or.inl rfl)).1
  have h0 := hinv.x0
  have h4 := hinv.x4
  have hrun := hinv.running
  have hf0 := stage2_fetch base arrlit_decode_0x940
  have hf1 := stage2_fetch base arrlit_decode_0x944
  have hf2 := stage2_fetch base arrlit_decode_0x948
  have hf3 := stage2_fetch base arrlit_decode_0x94c
  have hf4 := stage2_fetch base arrlit_decode_0x950
  have hf5 := stage2_fetch base arrlit_decode_0x954
  have hf6 := stage2_fetch base arrlit_decode_0x958
  have hf7 := stage2_fetch base arrlit_decode_0x95c
  have hf8 := stage2_fetch base arrlit_decode_0x960
  have hload := load_input64 base c entry d p0 hwf (by omega)
  generalize hb0 : padByte c p0 = b0 at hload
  generalize hb1 : padByte c (p0 + 1) = b1 at hload
  generalize hb2 : padByte c (p0 + 2) = b2 at hload
  generalize hb3 : padByte c (p0 + 3) = b3 at hload
  generalize hb4 : padByte c (p0 + 4) = b4 at hload
  generalize hb5 : padByte c (p0 + 5) = b5 at hload
  generalize hb6 : padByte c (p0 + 6) = b6 at hload
  generalize hb7 : padByte c (p0 + 7) = b7 at hload
  rw [live_tape1_split base c entry d σ.tape.size hm] at hload ⊢
  rw [← BitVec.add_zero (c.buf + BitVec.ofNat 64 p0)] at hload
  unfold Run
  wp_step
  refine step_ldr64_off (k := 2372#64) (by simp) (by simp [hrun]) hf1 (by regs_simp []) hload rfl ?_
  sym_block
  wp_step
  have hlitof : SimdJson.Model.Stage2.literalOf (classAt (inputOf c.input) p0) =
      some (Tape.tagNull, [0x6e, 0x75, 0x6c, 0x6c]) := by
    rw [hcls]; rfl
  have hsp := hinv.sp
  have h18 := hinv.x18
  by_cases hmt : (BitVec.truncate 32 (pack64 b0 b1 b2 b3 b4 b5 b6 b7) != 1819047278#32) = true
  · -- mismatch: `.Lfail`
    rw [if_pos hmt]
    have hne : b0 ≠ 0x6e#8 ∨ b1 ≠ 0x75#8 ∨ b2 ≠ 0x6c#8 ∨ b3 ≠ 0x6c#8 := by
      simp only [pack64] at hmt; bv_decide
    have hr : r = none := by
      rcases hne with h | h | h | h
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 0 (by decide) (by rw [Nat.add_zero, hb0]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 1 (by decide) (by rw [hb1]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 2 (by decide) (by rw [hb2]; exact h) hres
      · exact lit_mismatch_fail c σ p0 _ _ r hlitof 3 (by decide) (by rw [hb3]; exact h) hres
    subst hr
    rw [← live_tape1_split base c entry d σ.tape.size hm]
    exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp]) hinv.sp_aligned
      (by simp [h18]) (fun i h1 h2 => by simpa using hinv.vregs i h1 h2) hinv.sized
  · rw [if_neg hmt]
    wp_step
    wp_step
    wp_step
    have hw : (Tape.word Tape.tagNull 0).toBitVec = 7926335344172072960#64 := by decide
    rw [← hw, live_tape1_join base c entry d σ.tape.size hm]
    have hm4 : b0 = 0x6e#8 ∧ b1 = 0x75#8 ∧ b2 = 0x6c#8 ∧ b3 = 0x6c#8 := by
      simp only [pack64, bne_iff_ne, ne_eq, Decidable.not_not] at hmt; bv_decide
    have hf9 := stage2_fetch base arrlit_decode_0x964
    have hf10 := stage2_fetch base arrlit_decode_0x968
    have hf11 := stage2_fetch base arrlit_decode_0x96c
    have hf12 := stage2_fetch base arrlit_decode_0x970
    have hf13 := stage2_fetch base arrlit_decode_0x974
    have hf14 := stage2_fetch base arrlit_decode_0x978
    have hf15 := stage2_fetch base arrlit_decode_0x97c
    have hf16 := stage2_fetch base arrlit_decode_0x980
    have hf17 := stage2_fetch base arrlit_decode_0x984
    have hf18 := stage2_fetch base arrlit_decode_0x988
    have hf19 := stage2_fetch base arrlit_decode_0x98c
    have hf20 := stage2_fetch base arrlit_decode_0x990
    refine lit_after_store base c entry σ d s _ r 0x964#64 4168#64 96#64 p0 Tape.tagNull
      [0x6e, 0x75, 0x6c, 0x6c] hwf hinv hlitof (by decide) (by decide) ?_ (by simp) (by simp [hrun])
      (by simp) ?_ (fun i => by simp) (by regs_simp [h4]; exact tape_next _ _) ?_ hf9 hf10 hf11 hf12
      hf13 hf14 hf15 hf16 hf17 hf18 hf19 hf20 (by rw [BitVec.add_assoc]; rfl)
      (by rw [BitVec.add_assoc]; rfl) hres hcont
    · intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by simp at hi; omega) with rfl | rfl | rfl | rfl
      · simp [hb0, hm4.1]
      · simp [hb1, hm4.2.1]
      · simp [hb2, hm4.2.2.1]
      · simp [hb3, hm4.2.2.2]
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a4, a9, a10, a11, a12, a13, a14, a15⟩ := hr
      simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
        Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15]
    · regs_simp []
      rw [show p0 + ([0x6e, 0x75, 0x6c, 0x6c] : List UInt8).length = p0 + 4 from rfl, hb4]
      simp only [pack64]
      bv_decide

/-- **Literals in arrays**: `.La_true`, `.La_false`, `.La_null`. -/
theorem arr_literal : ArrLiteralStatement := by
  intro base c entry ctl σ d s r hwf happ hinv hres hcont
  cases ctl with
  | arrValue p0 => ?_
  | _ => simp [arrValueOf] at happ
  simp only [arrValueOf, List.mem_cons, List.not_mem_nil, or_false] at happ
  rcases happ with h | h | h
  · exact arr_true base c entry p0 σ d s r hwf h hinv hres hcont
  · exact arr_false base c entry p0 σ d s r hwf h hinv hres hcont
  · exact arr_null base c entry p0 σ d s r hwf h hinv hres hcont

end SimdJson.Stage2
