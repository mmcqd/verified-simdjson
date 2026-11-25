import SimdJson.Proofs.Stage2ArrLit
import SimdJson.Proofs.ObjKey.Spec

/-!
# Stage 2 objects: `OBJ_COMMA_KEY` at any site

`obj_comma_key_spec`: the macro `OBJ_COMMA_KEY slow, back` (`add x29, x29, #1; ldr w9, [x2, #4];
add x2, x2, #8; ldrb w10, [x0, x9]; cmp w10, #0x22; b.ne .Lfail; OBJ_KEY slow, back`), used after
a scalar member value when the byte right after it in the text is `,`: it performs the model's
`.objCont` step (the comma, then a key).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- `StateOk` at `.objCont` after skipping the comma's entry `σ₁.k` and reading the key's opening
    quote at entry `σ₁.k + 1`. -/
theorem ol_stateOk_comma {c : Call} {σ₁ : S} (hok : StateOk c (inputOf c.input) .objCont σ₁)
    (hlt2 : σ₁.k + 1 < c.indices.size) :
    StateOk c (inputOf c.input) .objCont { σ₁ with k := σ₁.k + 1 + 1, count := σ₁.count + 1 } := by
  have hk1 := hok.k_pos
  have hroom := hok.tape_room
  have hstr := hok.str_room
  simp only [pendingWords, pendingStrBytes] at hroom hstr
  have hm1 := idx_getD_lt c (a := σ₁.k - 1) (b := σ₁.k) (by omega) (by omega)
  have hm2 := idx_getD_lt c (a := σ₁.k) (b := σ₁.k + 1) (by omega) hlt2
  refine ⟨by simp, by show σ₁.k + 1 + 1 ≤ c.indices.size; omega,
    by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
    by simp; have := hok.count_le; omega, ?_, hok.bs_le,
    bs_first_of hok _ (by simp; omega) (by simp; omega),
    fun p hp => by simp at hp,
    fun _ => (hok.chain (by simp)).mono_k (by simp; omega), fun _ => hok.root_open (by simp)⟩
  simp only [pendingStrBytes, Nat.add_sub_cancel]
  omega

set_option maxHeartbeats 1000000 in
/-- **`OBJ_COMMA_KEY`** at the site `base + k` (its `OBJ_KEY` at `base + kk = base + (k + 24)`,
    with stub `base + ks` and `back` at `base + kb`), used right after a scalar member value was
    pushed (model state `σ₁` at `.objCont`, the frame of `Inv` there) when the byte after the
    scalar is `,`. The hypothesis `hcomma` says the index entry `σ₁.k` (if there is one) is that
    comma: the code skips it without reading it and expects the key's quote at entry `σ₁.k + 1`
    (when there is no such entry it reads a sentinel, `[` or `{`, and fails). -/
theorem obj_comma_key_spec (hSlow : StringSlowStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ₁ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8))
    (k kk ks kb o0 o1 o2 o3 o4 o5 o6 : BitVec 64)
    (hwf : c.WellFormed) (hpc : s.pc = base + k)
    -- the comma skip and the quote check
    (hc0 : (machineCode base).fetch (base + k) =
      some (.addSubImm .W64 .ADD (.gpr 29#5) (.gpr 29#5) 1#12 false))
    (hc1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.Offset (.gpr 2#5) 4#64)))
    (hc2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 8#12 false))
    (hc3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hc4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 34#12 false))
    (hc5 : (machineCode base).fetch (base + (k + 20#64)) = some (.bCond .NE o0))
    (ho0 : base + (k + 20#64) + o0 = base + Stage2Labels.fail)
    (hkk : k + 24#64 = kk)
    -- `OBJ_KEY` at `base + kk` (as in `obj_key_spec`)
    (hf0 : (machineCode base).fetch (base + kk) =
      some (.ldr .W32 .W32 false (.gpr 11#5) (.PostIndex (.gpr 2#5) 4#64)))
    (hf1 : (machineCode base).fetch (base + (kk + 4#64)) =
      some (.addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 8#5) .LSL 0))
    (hf2 : (machineCode base).fetch (base + (kk + 8#64)) = some (.bCond .HI o1))
    (hf3 : (machineCode base).fetch (base + (kk + 12#64)) =
      some (.addSubShift .W32 .SUB (.gpr 15#5) (.gpr 11#5) (.gpr 9#5) .LSL 0))
    (hf4 : (machineCode base).fetch (base + (kk + 16#64)) =
      some (.addSubImm .W32 .SUB (.gpr 12#5) (.gpr 15#5) 1#12 false))
    (hf5 : (machineCode base).fetch (base + (kk + 20#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 12#5) 32#12 false))
    (hf6 : (machineCode base).fetch (base + (kk + 24#64)) = some (.bCond .HI o2))
    (hsl1 : base + (kk + 8#64) + o1 = base + ks) (hsl2 : base + (kk + 24#64) + o2 = base + ks)
    (hg0 : (machineCode base).fetch (base + (kk + 28#64)) =
      some (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 0#5) (.gpr 9#5) .LSL 0))
    (hg1 : (machineCode base).fetch (base + (kk + 32#64)) =
      some (.addSubImm .W64 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false))
    (hg2 : (machineCode base).fetch (base + (kk + 36#64)) =
      some (.ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 13#5) 0#64)))
    (hg3 : (machineCode base).fetch (base + (kk + 40#64)) =
      some (.addSubExt .W64 .SUB (.gpr 10#5) .sp (.gpr 12#5) .UXTX 0))
    (hg4 : (machineCode base).fetch (base + (kk + 44#64)) =
      some (.ldpSimd .Q128 2#5 3#5 (.Offset (.gpr 10#5) 400#64)))
    (hg5 : (machineCode base).fetch (base + (kk + 48#64)) =
      some (.simdThreeSame true false 2#2 2#5 3#5 0#5 2#5))
    (hg6 : (machineCode base).fetch (base + (kk + 52#64)) =
      some (.simdThreeSame true false 2#2 3#5 3#5 1#5 3#5))
    (hg7 : (machineCode base).fetch (base + (kk + 56#64)) =
      some (.simdThreeSame true true 0#2 3#5 13#5 2#5 2#5))
    (hg8 : (machineCode base).fetch (base + (kk + 60#64)) =
      some (.simdThreeSame true true 0#2 2#5 13#5 25#5 25#5))
    (hg9 : (machineCode base).fetch (base + (kk + 64#64)) =
      some (.addSubShift .W64 .SUB (.gpr 14#5) (.gpr 5#5) (.gpr 28#5) .LSL 0))
    (hg10 : (machineCode base).fetch (base + (kk + 68#64)) =
      some (.logicalShift .W64 .ORR (.gpr 14#5) (.gpr 14#5) (.gpr 19#5) .LSL 0))
    (hg11 : (machineCode base).fetch (base + (kk + 72#64)) =
      some (.str .X64 (.gpr 14#5) (.PostIndex (.gpr 4#5) 8#64)))
    (hg12 : (machineCode base).fetch (base + (kk + 76#64)) =
      some (.str .W32 (.gpr 12#5) (.PostIndex (.gpr 5#5) 4#64)))
    (hg13 : (machineCode base).fetch (base + (kk + 80#64)) =
      some (.stpSimd .Q128 0#5 1#5 (.Offset (.gpr 5#5) 0#64)))
    (hg14 : (machineCode base).fetch (base + (kk + 84#64)) =
      some (.str .B8 .xzr (.RegOffset (.gpr 5#5) (.gpr 12#5) .UXTX 0)))
    (hg15 : (machineCode base).fetch (base + (kk + 88#64)) =
      some (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 5#5) (.gpr 15#5) .LSL 0))
    (hkb : kk + 92#64 = kb)
    (ht0 : (machineCode base).fetch (base + kb) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 4#64)))
    (ht1 : (machineCode base).fetch (base + (kb + 4#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (ht2 : (machineCode base).fetch (base + (kb + 8#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 58#12 false))
    (ht3 : (machineCode base).fetch (base + (kb + 12#64)) = some (.bCond .NE o3))
    (ht4 : (machineCode base).fetch (base + (kb + 16#64)) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 4#64)))
    (ht5 : (machineCode base).fetch (base + (kb + 20#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (ht6 : (machineCode base).fetch (base + (kb + 24#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 34#12 false))
    (ht7 : (machineCode base).fetch (base + (kb + 28#64)) = some (.bCond .EQ o4))
    (ht8 : (machineCode base).fetch (base + (kb + 32#64)) =
      some (.ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 7#5) (.gpr 10#5) .UXTX 0)))
    (ht9 : (machineCode base).fetch (base + (kb + 36#64)) =
      some (.ldr .W64 .X64 false (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 3)))
    (ht10 : (machineCode base).fetch (base + (kb + 40#64)) = some (.br (.gpr 12#5)))
    (ho3 : base + (kb + 12#64) + o3 = base + Stage2Labels.fail)
    (ho4 : base + (kb + 28#64) + o4 = base + Stage2Labels.o_str)
    (hs0 : (machineCode base).fetch (base + ks) = some (.bl o5))
    (hs1 : (machineCode base).fetch (base + ks + 4#64) = some (.b o6))
    (ho5 : base + ks + o5 = base + Stage2Labels.string_slow)
    (ho6 : base + ks + 4#64 + o6 = base + kb)
    -- the state
    (hinv : InvExceptPC base c entry .objCont σ₁ d s)
    (hcomma : ∀ h : σ₁.k < c.indices.size, byte (inputOf c.input) c.indices[σ₁.k] = 0x2c)
    (hres : Result (inputOf c.input) (step (inputOf c.input) .objCont σ₁) r)
    (hcont : Continues base c entry r (step (inputOf c.input) .objCont σ₁)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv
  have halign := hinv.sp_aligned
  have hok := hinv.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ₁.k := hok.k_pos
  have hkn : σ₁.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hrun : s.status = .Running := by simpa using hinv.running
  have hsp : s.sp = entry.sp - 432#64 := by simpa using hinv.sp
  have hR : ∀ r : Reg, (s.setPC (ctlPC base (inputOf c.input) .objCont)).readReg64 r =
      s.readReg64 r := fun r => by simp
  have h2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ₁.k) := by rw [← hR]; exact hinv.x2
  have h29 : s.readReg64 .x29 = BitVec.ofNat 64 σ₁.count := by rw [← hR]; exact hinv.x29
  have h0 : s.readReg64 .x0 = c.buf := by rw [← hR]; exact hinv.x0
  have h18 : s.readReg64 .x18 = entry.readReg64 .x18 := by rw [← hR]; exact hinv.x18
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
  have hidx2 : c.idx + BitVec.ofNat 64 (4 * σ₁.k) + 8#64 =
      c.idx + BitVec.ofNat 64 (4 * (σ₁.k + 1 + 1)) := by
    have e : BitVec.ofNat 64 (4 * (σ₁.k + 1 + 1)) = BitVec.ofNat 64 (4 * σ₁.k) + 8#64 := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [e, BitVec.add_assoc]
  have hload := load_idx base c entry d (σ₁.k + 1) hj1
  rw [← hidx] at hload
  have hroot := hok.root_open (by simp)
  rw [idx_getD_eq c hn0] at hroot
  unfold Run
  wp_step
  simp only [BitVec.add_assoc]
  refine step_ldr32_off (by simp) (by simp [hrun]) hc1 (by regs_simp [h2]) hload rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine step_ldrb_reg (by simp) (by simp [hrun]) hc3 (by regs_simp [h0]) (by regs_simp [])
    (load_input base c entry d _ hp1) rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  generalize hB : byte (inputOf c.input) (idxFinal c (σ₁.k + 1)).toNat = b at *
  by_cases hq : b = 0x22
  · -- the key's quote: entry `σ₁.k + 1` is a real one
    have hlt2 : σ₁.k + 1 < c.indices.size := by
      rcases Nat.lt_or_ge (σ₁.k + 1) c.indices.size with h | h
      · exact h
      · exfalso
        have hq' : (idxFinal c (σ₁.k + 1)).toNat = c.indices[0] := by
          rw [idxFinal_toNat c hwf _ hn0]
          simp only [show ¬ σ₁.k + 1 < c.indices.size by omega, ite_false, Array.getD,
            dif_pos hn0]
          rfl
        rw [hq'] at hB
        rw [← hB] at hq
        rcases hroot with h | h <;> rw [h] at hq <;> exact absurd hq (by decide)
    have hlt : σ₁.k < c.indices.size := by omega
    have hpk : (idxFinal c (σ₁.k + 1)).toNat = c.indices[σ₁.k + 1] := by
      rw [idxFinal_toNat c hwf _ hn0]
      simp only [hlt2, ite_true, Array.getD, dif_pos hlt2]
      rfl
    rw [hpk] at hB ⊢
    have hc : ¬ ((BitVec.zeroExtend 32 b.toBitVec != 34#32) = true) := by subst hq; decide
    rw [if_neg hc]
    have hstep : step (inputOf c.input) .objCont σ₁ =
        SimdJson.Model.Stage2.key (inputOf c.input)
          { σ₁ with k := σ₁.k + 1 + 1, count := σ₁.count + 1 } c.indices[σ₁.k + 1] := by
      have hnext2 := next_some (c := c) (σ := { σ₁ with k := σ₁.k + 1, count := σ₁.count + 1 }) hlt2
      simp only [step, next_some hlt, hcomma hlt]
      simp only [beq_self_eq_true, ite_true]
      rw [hnext2]
      simp only [hB, hq]
      rfl
    rw [hstep] at hres hcont
    have hok' := ol_stateOk_comma hok hlt2
    have hm1 := idx_getD_lt c (a := σ₁.k - 1) (b := σ₁.k + 1) (by omega) hlt2
    rw [idx_getD_eq c hlt2] at hm1
    have hstr := hok.str_room
    simp only [pendingStrBytes] at hstr
    refine obj_key_spec hSlow base c entry _ d _ r c.indices[σ₁.k + 1] kk ks kb o1 o2 o3 o4 o5 o6
      hwf (by simp [← hkk, BitVec.add_assoc]) (by simp [hrun]) hf0 hf1 hf2 hf3 hf4 hf5 hf6 hsl1 hsl2
      hg0 hg1 hg2 hg3 hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg12 hg13 hg14 hg15 hkb ht0 ht1 ht2 ht3 ht4
      ht5 ht6 ht7 ht8 ht9 ht10 ho3 ho4 hs0 hs1 ho5 ho6 ?_
      (by show (inputOf c.input).idx.getD (σ₁.k + 1 + 1 - 1) 0 = _
          rw [show σ₁.k + 1 + 1 - 1 = σ₁.k + 1 by omega, idx_getD_eq c hlt2])
      (hB.trans hq) (by regs_simp []) (by show σ₁.str.size + 3 ≤ _; omega) hres hcont
    unfold InvExceptPC
    refine inv_transfer hinv hok' (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp)
      (by regs_simp []) ?_ (fun p hp => by simp at hp) rfl rfl rfl rfl rfl
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a2, a9, a10, a11, a12, a13, a14, a15, a29⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a2, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a9,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a29]
    · regs_simp []
      apply BitVec.eq_of_toNat_eq; simp
  · -- not a quote (a sentinel's byte is `[` or `{`): `.Lfail`, and the model fails
    have hfail : step (inputOf c.input) .objCont σ₁ = .fail := by
      by_cases hlt : σ₁.k < c.indices.size
      · by_cases hlt2 : σ₁.k + 1 < c.indices.size
        · have hpk : (idxFinal c (σ₁.k + 1)).toNat = c.indices[σ₁.k + 1] := by
            rw [idxFinal_toNat c hwf _ hn0]
            simp only [hlt2, ite_true, Array.getD, dif_pos hlt2]
            rfl
          rw [hpk] at hB
          have hnext2 := next_some (c := c)
            (σ := { σ₁ with k := σ₁.k + 1, count := σ₁.count + 1 }) hlt2
          simp only [step, next_some hlt, hcomma hlt]
          simp only [beq_self_eq_true, ite_true]
          rw [hnext2]
          simp only [hB]
          rw [if_neg (by simpa using hq)]
        · have hnext2 := next_none (c := c)
            (σ := { σ₁ with k := σ₁.k + 1, count := σ₁.count + 1 }) hlt2
          simp only [step, next_some hlt, hcomma hlt]
          simp only [beq_self_eq_true, ite_true]
          rw [hnext2]
      · simp only [step, next_none hlt]
    rw [hfail] at hres
    rw [result_fail hres]
    have hc : (BitVec.zeroExtend 32 b.toBitVec != 34#32) = true := by
      have : b.toBitVec ≠ 34#8 := fun h => hq (UInt8.toBitVec_inj.mp h)
      simp; bv_decide
    rw [if_pos hc]
    exact fail_exit base c entry d _ (by simp) (by simp [hrun]) (by simp [hsp]) halign
      (by regs_simp [h18]) (fun i h1 h2 => by simpa using hinv.vregs i h1 h2) hinv.sized

end SimdJson.Stage2
