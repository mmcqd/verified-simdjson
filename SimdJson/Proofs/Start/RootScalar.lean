import SimdJson.Proofs.Start.RootNum
import SimdJson.Proofs.Stage2NumberPure

/-!
# Stage 2 entry: `.Lroot_scalar`

The first token is neither `[` nor `{`: `"` → `.Lroot_string`; otherwise there must be exactly
one token (`cmp x2, x3; b.ne .Lfail`), then the 8 bytes at the token are compared with `true`,
`null`, `false` (→ `.Lroot_lit`), else the generic number parser runs.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  initial pushNumber genericNumber spells rootTerminatedAt literalOf numberAt stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- What `start` does with a first token that is not `[` / `{`. -/
def st_scalarOut (inp : Input) (p : Nat) : Outcome :=
  if byte inp p == 0x22 then st_strOut inp (st_σ1 inp) p
  else if (st_σ1 inp).k != inp.idx.size then .fail
  else
    match literalOf (Stage2Tables.valueClass (byte inp p).toNat) with
    | some (tag, lit) =>
      if spells inp p lit && rootTerminatedAt inp (p + lit.length) then
        .next .docEnd { st_σ1 inp with tape := (st_σ1 inp).tape.push (Tape.word tag 0) }
      else .fail
    | none =>
      match numberAt inp p with
      | none => .fail
      | some (d, q) => if rootTerminatedAt inp q then .next .docEnd (pushNumber (st_σ1 inp) d)
        else .fail

theorem st_start_scalar (c : Call) (hn : 0 < c.indices.size)
    (hb1 : byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) ≠ 0x5b)
    (hb2 : byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) ≠ 0x7b) :
    start (inputOf c.input) = st_scalarOut (inputOf c.input) ((inputOf c.input).idx.getD 0 0) := by
  have hnx : SimdJson.Model.Stage2.next (inputOf c.input) (initial (inputOf c.input)) =
      some (c.indices[0], byte (inputOf c.input) c.indices[0], st_σ1 (inputOf c.input)) :=
    next_some (c := c) (σ := initial (inputOf c.input)) (by simp [initial]; exact hn)
  rw [idx_getD_eq c hn] at hb1 hb2 ⊢
  unfold start
  rw [hnx]
  have e1 : (byte (inputOf c.input) c.indices[0] == 0x5b) = false := by simp [hb1]
  have e2 : (byte (inputOf c.input) c.indices[0] == 0x7b) = false := by simp [hb2]
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem st_w_true (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (pack64 b0 b1 b2 b3 b4 b5 b6 b7).truncate 32 = 1702195828#32 ↔
      (b0 = 0x74#8 ∧ b1 = 0x72#8 ∧ b2 = 0x75#8 ∧ b3 = 0x65#8) := by
  unfold pack64; bv_decide

theorem st_w_null (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (pack64 b0 b1 b2 b3 b4 b5 b6 b7).truncate 32 = 1819047278#32 ↔
      (b0 = 0x6e#8 ∧ b1 = 0x75#8 ∧ b2 = 0x6c#8 ∧ b3 = 0x6c#8) := by
  unfold pack64; bv_decide

theorem st_w_false (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (pack64 b0 b1 b2 b3 b4 b5 b6 b7 &&& 0xffffffffff#64) = 435728179558#64 ↔
      (b0 = 0x66#8 ∧ b1 = 0x61#8 ∧ b2 = 0x6c#8 ∧ b3 = 0x73#8 ∧ b4 = 0x65#8) := by
  unfold pack64; bv_decide

theorem st_byte_of_pad (c : Call) (i : Nat) (v : UInt8) (hi : i < c.input.size)
    (h : padByte c i = v.toBitVec) : byte (inputOf c.input) i = v := by
  rw [padByte_lt c hi] at h; exact UInt8.toBitVec_inj.mp h

theorem st_spells_pad (c : Call) (p : Nat) (lit : List UInt8)
    (h : spells (inputOf c.input) p lit = true) :
    ∀ i, i < lit.length → padByte c (p + i) = (lit.getD i 0).toBitVec := by
  simp only [spells, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq, st_inputOf_size] at h
  intro i hi
  have h1 : p + lit.length ≤ c.input.size := of_decide_eq_true h.1
  rw [padByte_lt c (by omega), h.2 i hi]

/-- A first byte `t`, `f` or `n` is not a number. -/
theorem st_num_letter (c : Call) (p : Nat) (hp : p < c.input.size) (hsz : c.input.size < 2 ^ 31)
    (hb : byte (inputOf c.input) p = 0x74 ∨ byte (inputOf c.input) p = 0x66 ∨
      byte (inputOf c.input) p = 0x6e) :
    genericNumber (inputOf c.input) p true = none := by
  rw [SimdJson.Proofs.generic_number (inputOf c.input) p true hp hsz]
  have hrun : SimdJson.Model.Stage2.numberRun (inputOf c.input) ((inputOf c.input).bytes.size - p) p
      = [] := by
    rw [st_inputOf_size, show c.input.size - p = (c.input.size - p - 1) + 1 by omega]
    simp only [SimdJson.Model.Stage2.numberRun]
    have : SimdJson.Model.Stage2.isNumberChar (byte (inputOf c.input) p) = false := by
      rcases hb with h | h | h <;> rw [h] <;> decide
    simp [this]
  simp only [SimdJson.Model.Stage2.numberValue, numberAt, hrun]
  rfl

theorem st_lit_cases (b : UInt8) (tag : UInt8) (lit : List UInt8)
    (h : literalOf (Stage2Tables.valueClass b.toNat) = some (tag, lit)) :
    (b = 0x74 ∧ lit = [0x74, 0x72, 0x75, 0x65]) ∨ (b = 0x6e ∧ lit = [0x6e, 0x75, 0x6c, 0x6c]) ∨
      (b = 0x66 ∧ lit = [0x66, 0x61, 0x6c, 0x73, 0x65]) := by
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have hv : ∀ v : Nat, b.toNat = v → b = UInt8.ofNat v := by
    intro v hv; rw [← hv]; simp
  unfold literalOf at h
  split at h
  · rename_i h3
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    left; refine ⟨?_, h.2.symm⟩
    unfold Stage2Tables.valueClass at h3
    repeat' (split at h3 <;> try omega)
    all_goals (first | omega | exact hv _ (by omega))
  · split at h
    · rename_i _ h4
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      right; right; refine ⟨?_, h.2.symm⟩
      unfold Stage2Tables.valueClass at h4
      repeat' (split at h4 <;> try omega)
      all_goals (first | omega | exact hv _ (by omega))
    · split at h
      · rename_i _ _ h5
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        right; left; refine ⟨?_, h.2.symm⟩
        unfold Stage2Tables.valueClass at h5
        repeat' (split at h5 <;> try omega)
        all_goals (first | omega | exact hv _ (by omega))
      · cases h

set_option maxHeartbeats 2000000 in
theorem st_root_scalar (hSlow : StringSlowStatement) (hGen : GenericRoutineStatement)
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat) (hwf : c.WellFormed)
    (hpc : s.pc = base + Stage2Labels.root_scalar)
    (hinv : InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s)
    (hp : (inputOf c.input).idx.getD 0 0 = p)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx10 : s.readReg64 .x10 = (byte (inputOf c.input) p).toBitVec.zeroExtend 64)
    (hres : Result (inputOf c.input) (st_scalarOut (inputOf c.input) p) r)
    (hcont : Continues base c entry r (st_scalarOut (inputOf c.input) p)) :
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
  have hx0 : s.readReg64 .x0 = c.buf := by have := hinv0.x0; simpa using this
  have hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * 1) := by
    have := hinv0.x2; simpa [initial] using this
  have hx3 : s.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size) := by
    have := hinv0.x3; simpa using this
  have hf0 := stage2_fetch base st_decode_0x1870
  have hf1 := stage2_fetch base st_decode_0x1874
  have hf2 := stage2_fetch base st_decode_0x1878
  have hf3 := stage2_fetch base st_decode_0x187c
  have hf4 := stage2_fetch base st_decode_0x1880
  have hf5 := stage2_fetch base st_decode_0x1884
  have hf6 := stage2_fetch base st_decode_0x1888
  have hf7 := stage2_fetch base st_decode_0x188c
  have hf8 := stage2_fetch base st_decode_0x1890
  have hf9 := stage2_fetch base st_decode_0x1894
  have hmv : ∀ s' : State, s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15] →
        s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s' :=
    fun s' h1 h2 h3 h4 => st_invx_move hinv h1 h2 h3 h4
  unfold Run
  wp_step
  wp_step
  by_cases hq : byte (inputOf c.input) p = 0x22
  · rw [if_pos (by rw [hq]; decide)]
    have e : st_scalarOut (inputOf c.input) p = st_strOut (inputOf c.input) (st_σ1 (inputOf c.input)) p := by
      simp [st_scalarOut, hq]
    rw [e] at hres hcont
    exact st_root_string hSlow base c entry d _ r p hwf (by simp [Stage2Labels.root_string])
      (hmv _ (by simp [hrun]) (by simp) (fun r _ => by simp) (fun i => by simp)) (by simp [hx9]) hp hq
      hres hcont
  have hq' : ¬ ((BitVec.zeroExtend 32 (byte (inputOf c.input) p).toBitVec == 34#32) = true) := by
    intro h; apply hq; simp only [beq_iff_eq] at h
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp at this; simpa using this
  rw [if_neg hq']
  wp_step
  wp_step
  by_cases h1 : c.indices.size ≠ 1
  · have hne : (c.idx + 4#64 != c.idx + BitVec.ofNat 64 (4 * c.indices.size)) = true := by
      have := ofNat_ne_of_lt (show 4 * 1 < 2 ^ 64 by omega) (show 4 * c.indices.size < 2 ^ 64 by omega)
        (by omega) c.idx
      simpa using this
    rw [if_pos hne]
    have e : st_scalarOut (inputOf c.input) p = .fail := by
      have : ((st_σ1 (inputOf c.input)).k != (inputOf c.input).idx.size) = true := by
        show (1 != c.indices.size) = true; simp; omega
      simp [st_scalarOut, hq, this]
    rw [e] at hres
    rw [result_fail hres]
    exact st_fail_invx hinv (by simp) (by simp [hrun]) (by simp) (by regs_simp []) (fun i => by simp)
  simp only [ne_eq, Decidable.not_not] at h1
  have hne : ¬ ((c.idx + 4#64 != c.idx + BitVec.ofNat 64 (4 * c.indices.size)) = true) := by
    rw [h1]; simp
  rw [if_neg hne]
  wp_step
  have hld := load_input64 base c entry d p hwf (by omega)
  rw [show c.buf + BitVec.ofNat 64 p = c.buf + BitVec.ofNat 64 p + 0#64 by simp] at hld
  refine st_step_ldr64_off (k := 0x1884#64) (by simp) (by simp [hrun]) hf5 (by regs_simp [hx0, hx9])
    hld rfl ?_
  generalize hW : pack64 (padByte c p) (padByte c (p + 1)) (padByte c (p + 2)) (padByte c (p + 3))
    (padByte c (p + 4)) (padByte c (p + 5)) (padByte c (p + 6)) (padByte c (p + 7)) = W
  have hk1 : ((st_σ1 (inputOf c.input)).k != (inputOf c.input).idx.size) = false := by
    show (1 != c.indices.size) = false; simp [h1]
  have hqf : (byte (inputOf c.input) p == 0x22) = false := by simp [hq]
  -- the literal branch, for any of the three literals
  have hlit : ∀ (s' : State) (tag : UInt8) (lit : List UInt8) (bv : UInt8),
      s'.pc = base + Stage2Labels.root_lit → s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15] →
        s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      byte (inputOf c.input) p = bv →
      literalOf (Stage2Tables.valueClass bv.toNat) = some (tag, lit) →
      4 ≤ lit.length → lit.length ≤ 5 →
      (∀ i, i < lit.length → padByte c (p + i) = (lit.getD i 0).toBitVec) →
      s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 p →
      s'.readReg64 .x15 = BitVec.ofNat 64 lit.length →
      s'.readReg64 .x14 = (Tape.word tag 0).toBitVec →
      SepWP (machineCode base) (returnAddress entry) s' (LiveMemory base c entry d)
        (FinalPost c entry r) := by
    intro s' tag lit bv hpc' hrun' hsp' hr' hv' hbv hlo h4 h5 hm h12 h15 h14
    have e : st_scalarOut (inputOf c.input) p =
        if spells (inputOf c.input) p lit && rootTerminatedAt (inputOf c.input) (p + lit.length)
          then .next .docEnd { st_σ1 (inputOf c.input) with
            tape := (st_σ1 (inputOf c.input)).tape.push (Tape.word tag 0) }
          else .fail := by
      have hqf' : (bv == 0x22) = false := by rw [← hbv]; exact hqf
      simp only [st_scalarOut, hbv, hqf', hk1, Bool.false_eq_true, ↓reduceIte, hlo]
    rw [e] at hres hcont
    exact st_root_lit_tail base c entry d s' r p tag lit hwf hpc'
      (hmv s' hrun' hsp' hr' hv') hp h4 h5 hm h12 h15 h14 hres hcont
  have hfa := stage2_fetch base st_decode_0x18d4
  have hfb := stage2_fetch base st_decode_0x18d8
  have hfc := stage2_fetch base st_decode_0x18dc
  have hga := stage2_fetch base st_decode_0x18e0
  have hgb := stage2_fetch base st_decode_0x18e4
  have hgc := stage2_fetch base st_decode_0x18e8
  have hha := stage2_fetch base st_decode_0x18ec
  have hhb := stage2_fetch base st_decode_0x18f0
  have hf10 := stage2_fetch base st_decode_0x1898
  have hf11 := stage2_fetch base st_decode_0x189c
  have hf12 := stage2_fetch base st_decode_0x18a0
  have hf13 := stage2_fetch base st_decode_0x18a4
  have hf14 := stage2_fetch base st_decode_0x18a8
  have hf15 := stage2_fetch base st_decode_0x18ac
  have hf16 := stage2_fetch base st_decode_0x18b0
  have hf17 := stage2_fetch base st_decode_0x18b4
  have hf18 := stage2_fetch base st_decode_0x18b8
  have hf19 := stage2_fetch base st_decode_0x18bc
  have hregs_simp : ∀ (t : State), True := fun _ => trivial
  wp_step
  wp_step
  wp_step
  wp_step
  by_cases ht : BitVec.truncate 32 W = 1702195828#32
  · rw [if_pos (by simp [ht])]
    rw [← hW] at ht
    obtain ⟨b0, b1, b2, b3⟩ := (st_w_true _ _ _ _ _ _ _ _).mp ht
    wp_step
    wp_step
    wp_step
    refine hlit _ Tape.tagTrue [0x74, 0x72, 0x75, 0x65] 0x74 (by simp [Stage2Labels.root_lit])
      (by simp [hrun]) (by simp) ?_ (fun i => by simp) (st_byte_of_pad c p 0x74 hpi (by simpa using b0))
      (by decide) (by decide) (by decide) ?_ (by regs_simp [hx0, hx9]) (by regs_simp []; try rfl)
      (by regs_simp []; try decide)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.1,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.1,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.1,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.2]
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
      rcases this with rfl | rfl | rfl | rfl
      · simpa using b0
      · simpa using b1
      · simpa using b2
      · simpa using b3
  rw [if_neg (by simp [ht])]
  wp_step
  wp_step
  wp_step
  wp_step
  by_cases hn : BitVec.truncate 32 W = 1819047278#32
  · rw [if_pos (by simp [hn])]
    rw [← hW] at hn
    obtain ⟨b0, b1, b2, b3⟩ := (st_w_null _ _ _ _ _ _ _ _).mp hn
    wp_step
    wp_step
    wp_step
    refine hlit _ Tape.tagNull [0x6e, 0x75, 0x6c, 0x6c] 0x6e (by simp [Stage2Labels.root_lit])
      (by simp [hrun]) (by simp) ?_ (fun i => by simp) (st_byte_of_pad c p 0x6e hpi (by simpa using b0))
      (by decide) (by decide) (by decide) ?_ (by regs_simp [hx0, hx9]) (by regs_simp []; try rfl)
      (by regs_simp []; try decide)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.1,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.1,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.1,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.2]
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
      rcases this with rfl | rfl | rfl | rfl
      · simpa using b0
      · simpa using b1
      · simpa using b2
      · simpa using b3
  rw [if_neg (by simp [hn])]
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  by_cases hfa' : W &&& 1099511627775#64 = 435728179558#64
  · rw [if_pos (by simp [hfa'])]
    rw [← hW] at hfa'
    obtain ⟨b0, b1, b2, b3, b4⟩ := (st_w_false _ _ _ _ _ _ _ _).mp hfa'
    wp_step
    wp_step
    refine hlit _ Tape.tagFalse [0x66, 0x61, 0x6c, 0x73, 0x65] 0x66 (by simp [Stage2Labels.root_lit])
      (by simp [hrun]) (by simp) ?_ (fun i => by simp) (st_byte_of_pad c p 0x66 hpi (by simpa using b0))
      (by decide) (by decide) (by decide) ?_ (by regs_simp [hx0, hx9]) (by regs_simp []; try rfl)
      (by regs_simp []; try decide)
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.1,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.1,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.1,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.2]
    · intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hi; omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · simpa using b0
      · simpa using b1
      · simpa using b2
      · simpa using b3
      · simpa using b4
  rw [if_neg (by simp [hfa'])]
  rw [← hW] at ht hn hfa'
  have hgen := SimdJson.Proofs.generic_number (inputOf c.input) p true hpi hsz
  refine st_root_number hGen base c entry d _ r p (st_scalarOut (inputOf c.input) p) hwf (by simp)
    (hmv _ (by simp [hrun]) (by simp) ?_ (fun i => by simp)) hpi (by regs_simp [hx9])
    (by regs_simp [hx10]) ?_ ?_ hres hcont
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.1,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.1,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.1,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2.2.2.2.2.2]
  all_goals cases hlo : literalOf (Stage2Tables.valueClass (byte (inputOf c.input) p).toNat) with
    | some tl =>
      obtain ⟨tag, lit⟩ := tl
      rcases st_lit_cases _ _ _ hlo with ⟨hb, hl⟩ | ⟨hb, hl⟩ | ⟨hb, hl⟩
      all_goals first
        | (intro dn hg; rw [st_num_letter c p hpi hsz (by simp [hb])] at hg; cases hg)
        | (intro _
           have hsp : spells (inputOf c.input) p lit = false := by
             cases hs : spells (inputOf c.input) p lit
             · rfl
             · exfalso
               have hm := st_spells_pad c p lit hs
               subst hl
               first
                 | exact ht ((st_w_true _ _ _ _ _ _ _ _).mpr ⟨by simpa using hm 0 (by decide),
                     by simpa using hm 1 (by decide), by simpa using hm 2 (by decide),
                     by simpa using hm 3 (by decide)⟩)
                 | exact hn ((st_w_null _ _ _ _ _ _ _ _).mpr ⟨by simpa using hm 0 (by decide),
                     by simpa using hm 1 (by decide), by simpa using hm 2 (by decide),
                     by simpa using hm 3 (by decide)⟩)
                 | exact hfa' ((st_w_false _ _ _ _ _ _ _ _).mpr ⟨by simpa using hm 0 (by decide),
                     by simpa using hm 1 (by decide), by simpa using hm 2 (by decide),
                     by simpa using hm 3 (by decide), by simpa using hm 4 (by decide)⟩)
           simp only [st_scalarOut, hqf, hk1, Bool.false_eq_true, ↓reduceIte, hlo, hsp,
             Bool.false_and])
    | none =>
      cases hna : numberAt (inputOf c.input) p with
      | none =>
        first
          | (intro dn hg
             rw [hgen] at hg
             simp [SimdJson.Model.Stage2.numberValue, hna] at hg)
          | (intro _
             simp only [st_scalarOut, hqf, hk1, Bool.false_eq_true, ↓reduceIte, hlo, hna])
      | some dq =>
        obtain ⟨d0, q⟩ := dq
        by_cases hrt : rootTerminatedAt (inputOf c.input) q = true
        · first
            | (intro dn hg
               rw [hgen] at hg
               simp [SimdJson.Model.Stage2.numberValue, hna, hrt] at hg
               subst hg
               simp only [st_scalarOut, hqf, hk1, Bool.false_eq_true, ↓reduceIte, hlo, hna, hrt])
            | (intro hg
               rw [hgen] at hg
               simp [SimdJson.Model.Stage2.numberValue, hna, hrt] at hg)
        · first
            | (intro dn hg
               rw [hgen] at hg
               simp [SimdJson.Model.Stage2.numberValue, hna, hrt] at hg)
            | (intro _
               simp only [st_scalarOut, hqf, hk1, Bool.false_eq_true, ↓reduceIte, hlo, hna, hrt])

end SimdJson.Stage2
