import SimdJson.Proofs.NumTail.ExpMem
import SimdJson.Proofs.NumTail.ElExec
import SimdJson.Proofs.NumTail.ExpArith

/-!
# Number tails: the inline exponent parser (label `6:` of `NUMBER`) at any site
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (fastExp FastScan decVal digitVal isSignChar isTerminator)

set_option linter.literalFetch false

/-- Normalise `base + (k + a) + b` program counters. -/
local macro "nsimp" : tactic => `(tactic| simp only [BitVec.add_assoc, BitVec.reduceAdd])

theorem sign_test_bv (v : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 v - 43#32) &&&
        18446744065119617021#64) == 0#32) = (v == 0x2b#8 || v == 0x2d#8) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
  bv_decide

theorem isSignChar_bv (b : UInt8) : isSignChar b = (b.toBitVec == 0x2b#8 || b.toBitVec == 0x2d#8) := by
  unfold isSignChar
  rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq, ← UInt8.toBitVec_inj]; rfl

theorem ds_addr (a : BitVec 64) (x : Nat) (b : UInt8) :
    (if ¬(BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec - 43#32) &&&
        18446744065119617021#64) == 0#32) = true then a + BitVec.ofNat 64 (x + 1)
      else a + BitVec.ofNat 64 (x + 1) + 1#64) =
      a + BitVec.ofNat 64 (if isSignChar b then x + 2 else x + 1) := by
  rw [sign_test_bv, ← isSignChar_bv]
  cases isSignChar b
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, not_false_eq_true, ite_true, if_true,
      ite_false, if_false, not_true_eq_false]
    bv_omega

theorem ofInt_pm (eb : Int) (v : BitVec 32) (neg : Bool) :
    BitVec.ofInt 64 (if neg then eb - (v.toNat : Int) else eb + (v.toNat : Int)) =
      BitVec.ofInt 64 eb + (if neg then -(v.zeroExtend 64) else v.zeroExtend 64) := by
  have hv := v.isLt
  cases neg
  · apply BitVec.eq_of_toNat_eq
    simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofInt, BitVec.toNat_add,
      BitVec.toNat_setWidth]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [ite_true, BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_neg,
      BitVec.toNat_setWidth]
    omega

theorem beq_2d (b : UInt8) : (b == 0x2d) = (b.toBitVec == 45#8) := by
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, ← UInt8.toBitVec_inj]; rfl

theorem fast_exp_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (k o1 o2 failpc genpc : BitVec 64) (rd : Nat → UInt8) (sig : Nat) (ebase : Int) (x : Nat)
    (hwf : c.WellFormed)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.fmovGprVec true 1#2 0#2 7#3 14#5 0#5))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.fmovGprVec true 1#2 0#2 7#3 13#5 1#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.PreIndex (.gpr 12#5) 1#64)))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 45#12 false))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.condSelect .W32 .CSINC (.gpr 14#5) .xzr .xzr .NE))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.addSubImm .W32 .SUB (.gpr 15#5) (.gpr 10#5) 43#12 false))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.logicalImm .W32 .ANDS .xzr (.gpr 15#5) 18446744065119617021#64))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.condSelect .W64 .CSINC (.gpr 12#5) (.gpr 12#5) (.gpr 12#5) .NE))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.ldr .W32 .W32 false (.gpr 12#5) (.Offset (.gpr 12#5) 0#64)))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.logicalImm .W32 .AND (.gpr 15#5) (.gpr 12#5) 1095216660735#64))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.addSubImm .W32 .SUB (.gpr 15#5) (.gpr 15#5) 48#12 false))
    (hf11 : (machineCode base).fetch (base + (k + 44#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 15#5) 9#12 false))
    (hf12 : (machineCode base).fetch (base + (k + 48#64)) =
      some (.bCond .HI o1))
    (hf13 : (machineCode base).fetch (base + (k + 52#64)) =
      some (.bitfield .W32 .UBFM (.gpr 10#5) (.gpr 12#5) 8 15))
    (hf14 : (machineCode base).fetch (base + (k + 56#64)) =
      some (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 48#12 false))
    (hf15 : (machineCode base).fetch (base + (k + 60#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 9#12 false))
    (hf16 : (machineCode base).fetch (base + (k + 64#64)) =
      some (.addSubShift .W32 .ADD (.gpr 13#5) (.gpr 15#5) (.gpr 15#5) .LSL 2))
    (hf17 : (machineCode base).fetch (base + (k + 68#64)) =
      some (.addSubShift .W32 .ADD (.gpr 13#5) (.gpr 10#5) (.gpr 13#5) .LSL 1))
    (hf18 : (machineCode base).fetch (base + (k + 72#64)) =
      some (.condSelect .W32 .CSEL (.gpr 15#5) (.gpr 13#5) (.gpr 15#5) .LS))
    (hf19 : (machineCode base).fetch (base + (k + 76#64)) =
      some (.condSelect .W32 .CSINC (.gpr 13#5) .xzr .xzr .HI))
    (hf20 : (machineCode base).fetch (base + (k + 80#64)) =
      some (.bitfield .W32 .UBFM (.gpr 10#5) (.gpr 12#5) 16 23))
    (hf21 : (machineCode base).fetch (base + (k + 84#64)) =
      some (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 48#12 false))
    (hf22 : (machineCode base).fetch (base + (k + 88#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 13#5) 1#12 false))
    (hf23 : (machineCode base).fetch (base + (k + 92#64)) =
      some (.condCompareImm .W32 true (.gpr 10#5) 9#5 2#4 .EQ))
    (hf24 : (machineCode base).fetch (base + (k + 96#64)) =
      some (.addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 15#5) .LSL 1))
    (hf25 : (machineCode base).fetch (base + (k + 100#64)) =
      some (.addSubShift .W32 .ADD (.gpr 10#5) (.gpr 10#5) (.gpr 15#5) .LSL 3))
    (hf26 : (machineCode base).fetch (base + (k + 104#64)) =
      some (.condSelect .W32 .CSEL (.gpr 15#5) (.gpr 10#5) (.gpr 15#5) .LS))
    (hf27 : (machineCode base).fetch (base + (k + 108#64)) =
      some (.condSelect .W32 .CSINC (.gpr 13#5) (.gpr 13#5) (.gpr 13#5) .HI))
    (hf28 : (machineCode base).fetch (base + (k + 112#64)) =
      some (.bitfield .W32 .UBFM (.gpr 10#5) (.gpr 12#5) 24 31))
    (hf29 : (machineCode base).fetch (base + (k + 116#64)) =
      some (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 10#5) 48#12 false))
    (hf30 : (machineCode base).fetch (base + (k + 120#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 13#5) 2#12 false))
    (hf31 : (machineCode base).fetch (base + (k + 124#64)) =
      some (.condCompareImm .W32 true (.gpr 10#5) 9#5 2#4 .EQ))
    (hf32 : (machineCode base).fetch (base + (k + 128#64)) =
      some (.bCond .LS o2))
    (hf33 : (machineCode base).fetch (base + (k + 132#64)) =
      some (.addSubImm .W32 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false))
    (hf34 : (machineCode base).fetch (base + (k + 136#64)) =
      some (.bitfield .W32 .UBFM (.gpr 13#5) (.gpr 13#5) 29 28))
    (hf35 : (machineCode base).fetch (base + (k + 140#64)) =
      some (.dataProc2 .W32 .LSRV (.gpr 10#5) (.gpr 12#5) (.gpr 13#5)))
    (hf36 : (machineCode base).fetch (base + (k + 144#64)) =
      some (.logicalImm .W32 .AND (.gpr 10#5) (.gpr 10#5) 1095216660735#64))
    (hf37 : (machineCode base).fetch (base + (k + 148#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 14#5) 0#12 false))
    (hf38 : (machineCode base).fetch (base + (k + 152#64)) =
      some (.condSelect .W64 .CSNEG (.gpr 15#5) (.gpr 15#5) (.gpr 15#5) .EQ))
    (hf39 : (machineCode base).fetch (base + (k + 156#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 1#5 13#5))
    (hf40 : (machineCode base).fetch (base + (k + 160#64)) =
      some (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 15#5) .LSL 0))
    (hf41 : (machineCode base).fetch (base + (k + 164#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 0#5 14#5))
    (hfail_t : base + (k + 48#64) + o1 = failpc) (hgen_t : base + (k + 128#64) + o2 = genpc)
    (hrd : ∀ i, i < c.input.size + 64 → (rd i).toBitVec = padByte c i)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 x) (hx : x + 6 ≤ c.input.size + 64)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 ebase)
    (hfail : fastExp rd sig ebase x = .fail → ∀ s' : State, s'.pc = failpc →
      KeepsVT [.x10, .x12, .x13, .x14, .x15] [0#5, 1#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hgen : fastExp rd sig ebase x = .generic → ∀ s' : State, s'.pc = genpc →
      KeepsVT [.x10, .x12, .x13, .x14, .x15] [0#5, 1#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hnum : ∀ (e : Int) (q : Nat),
      fastExp rd sig ebase x = (if isTerminator (rd q) then .el sig e q else .fail) →
      x + 2 ≤ q → q ≤ x + 5 → -999 ≤ e - ebase → e - ebase ≤ 999 →
      ∀ s' : State, s'.pc = base + (k + 168#64) →
      KeepsVT [.x10, .x12, .x13, .x14, .x15] [0#5, 1#5] s s' →
      s'.readReg64 .x14 = BitVec.ofNat 64 sig → s'.readReg64 .x13 = BitVec.ofInt 64 e →
      s'.readReg64 .x10 = (rd q).toBitVec.zeroExtend 64 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  wp_step; nsimp; wp_step; nsimp
  have hA : c.buf + BitVec.ofNat 64 x + 1#64 = c.buf + BitVec.ofNat 64 (x + 1) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine nt_step_ldrb_pre (a := c.buf + BitVec.ofNat 64 x) (by simp) (by simp [hrun]) hf2
    (by regs_simp [hx12, ProofLib.State.readReg64_writeVReg128])
    (by rw [hA]; exact load_pad8 base c entry d (x + 1) hwf (by omega)) rfl ?_
  rw [hA, ← hrd (x + 1) (by omega)]
  generalize hb1 : rd (x + 1) = b1
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  rw [ds_addr]
  generalize hds : (if isSignChar b1 then x + 2 else x + 1) = ds
  have hdsx : ds ≤ x + 2 := by rw [← hds]; split <;> omega
  nsimp
  refine step_ldr32_off (a := c.buf + BitVec.ofNat 64 ds) (by simp) (by simp [hrun]) hf8
    (by regs_simp []) (by rw [BitVec.add_zero]; exact load_pad32 base c entry d ds hwf (by omega)) rfl ?_
  rw [← hrd ds (by omega), ← hrd (ds + 1) (by omega), ← hrd (ds + 2) (by omega),
    ← hrd (ds + 3) (by omega)]
  generalize hc0 : rd ds = c0
  generalize hc1 : rd (ds + 1) = c1
  generalize hc2 : rd (ds + 2) = c2
  generalize hc3 : rd (ds + 3) = c3
  have hv := valBV_toNat rd ds
  have hd0' := isDigit_dg (rd ds)
  have hd1' := isDigit_dg (rd (ds + 1))
  have hd2' := isDigit_dg (rd (ds + 2))
  have hd3' := isDigit_dg (rd (ds + 3))
  have hneg' := beq_2d b1
  simp only [hc0, hc1, hc2, hc3] at hv hd0' hd1' hd2' hd3'
  generalize hW : pack32 c0.toBitVec c1.toBitVec c2.toBitVec c3.toBitVec = W
  generalize hB1 : b1.toBitVec = B1 at hneg'
  simp only [pack32] at hW
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  generalize hD0 : BitVec.truncate 32 (BitVec.zeroExtend 64 W &&& 255#64) - 48#32 = D0
  have hD0c : (9#32).ult D0 = !dg c0.toBitVec := by simp only [dg]; bv_decide
  by_cases hd0 : (9#32).ult D0 = true
  · rw [if_pos hd0]
    have hfe : fastExp rd sig ebase x = .fail := by
      have h0 : isDigit c0 = false := by rw [hd0', ← Bool.not_eq_true', ← hD0c]; exact hd0
      unfold fastExp
      simp only [hb1, hds, hc0, h0, Bool.not_false, ite_true]
    refine hfail hfe _ (by simp) ⟨by simp [hrun], by simp, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a10, a12, a13, a14, a15⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15,
        ProofLib.State.readReg64_writeVReg128]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hi.1, hi.2]
  rw [if_neg hd0]
  have hc0d : isDigit c0 = true := by
    rw [hd0']; rw [hD0c] at hd0; simpa using hd0
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  generalize hD1 : BitVec.truncate 32 (BitVec.zeroExtend 64 W >>> 8 &&& 255#64) - 48#32 = D1
  generalize hV2 : (if D1.ule 9#32 = true then BitVec.truncate 64 (D1 + (D0 + D0 <<< 2) <<< 1)
    else BitVec.truncate 64 D0) = V2
  generalize hE1 : (if (9#32).ult D1 = true then 0#64 else 1#64) = E1
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  generalize hD2 : BitVec.truncate 32 (BitVec.zeroExtend 64 W >>> 16 &&& 255#64) - 48#32 = D2
  generalize hLS3 : (if (BitVec.truncate 32 E1 == 1#32) = true then D2.ule 9#32
    else ConditionHolds CondCode.LS { c := true }) = LS3
  generalize hV3 : (if LS3 = true then
      BitVec.truncate 64 (D2 + (BitVec.truncate 32 V2 <<< 1 + BitVec.truncate 32 V2 <<< 3))
    else BitVec.truncate 64 (BitVec.truncate 32 V2)) = V3
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  generalize hHI3 : (if (BitVec.truncate 32 E1 == 1#32) = true then (9#32).ult D2
    else ConditionHolds CondCode.HI { c := true }) = HI3
  generalize hE2 : (if HI3 = true then BitVec.truncate 64 (BitVec.truncate 32 E1)
    else BitVec.truncate 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 E1) + 1#64))) = E2
  generalize hE2w : (if HI3 = true then BitVec.truncate 32 E1
    else BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 E1) + 1#64)) = E2w
  generalize hD3 : BitVec.truncate 32 (BitVec.zeroExtend 64 W >>> 24) - 48#32 = D3
  generalize hGEN : (if (E2w == 2#32) = true then D3.ule 9#32
    else ConditionHolds CondCode.LS { c := true }) = GEN
  simp only [ConditionHolds] at hLS3 hHI3 hGEN
  have hG : GEN = (dg c1.toBitVec && dg c2.toBitVec && dg c3.toBitVec) := by
    simp only [dg]; bv_decide
  by_cases hg : GEN = true
  · rw [if_pos hg]
    have hfe : fastExp rd sig ebase x = .generic := by
      rw [hG] at hg
      simp only [Bool.and_eq_true] at hg
      have h1 : isDigit c1 = true := by rw [hd1']; exact hg.1.1
      have h2 : isDigit c2 = true := by rw [hd2']; exact hg.1.2
      have h3 : isDigit c3 = true := by rw [hd3']; exact hg.2
      unfold fastExp
      simp only [hb1, hds, hc0, hc1, hc2, hc3, hc0d, h1, h2, h3, Bool.not_true, Bool.false_eq_true,
        ite_false, beq_self_eq_true, Bool.and_self, ite_true]
    refine hgen hfe _ (by simp) ⟨by simp [hrun], by simp, ?_, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a10, a12, a13, a14, a15⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15,
        ProofLib.State.readReg64_writeVReg128]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hi.1, hi.2]
  rw [if_neg hg]
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  generalize hNC : ((if (BitVec.zeroExtend 32 B1 != 45#32) = true then 0#32 else 1#32) == 0#32) = NC
  have hNCb : NC = !(B1 == 45#8) := by bv_decide
  have hV3' : V3 = (valBV c0.toBitVec c1.toBitVec c2.toBitVec).zeroExtend 64 := by
    simp only [valBV, dg]; bv_decide
  obtain ⟨hvn, hv999⟩ := hv hc0d
  generalize hVB : valBV c0.toBitVec c1.toBitVec c2.toBitVec = VB at hV3' hvn
  have hV3 := hV3'
  have hdsl : x + 1 ≤ ds := by rw [← hds]; split <;> omega
  by_cases h1 : isDigit c1 = true
  · by_cases h2 : isDigit c2 = true
    · have h3 : isDigit c3 = false := by
        rw [hG] at hg; rw [hd1'] at h1; rw [hd2'] at h2; rw [hd3']; simpa [h1, h2] using hg
      have hdg : dg c1.toBitVec = true ∧ dg c2.toBitVec = true ∧ dg c3.toBitVec = false :=
        ⟨by rw [← hd1']; exact h1, by rw [← hd2']; exact h2, by rw [← hd3']; exact h3⟩
      have hvn' : VB.toNat = decVal rd ds 3 := by rw [hvn]; simp [h1, h2, h3]
      have hE2v : BitVec.truncate 32 E2 = 2#32 := by
        have := hdg; simp only [dg] at this; bv_decide
      have hfe : fastExp rd sig ebase x = (if isTerminator (rd (ds + 3)) then
          .el sig (if b1 == 0x2d then ebase - (decVal rd ds 3 : Int) else ebase + (decVal rd ds 3 : Int))
            (ds + 3) else .fail) := by
        unfold fastExp
        simp only [hb1, hds, hc0, hc1, hc2, hc3, hc0d, h1, h2, h3, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_false, ite_true, Bool.and_false, Bool.false_and, Bool.and_self]
        all_goals rfl
      refine hnum _ (ds + 3) hfe (by omega) (by omega) (by split <;> omega) (by split <;> omega) _
        (by simp [BitVec.add_assoc]) ⟨by simp [hrun], by simp, ?_, ?_⟩
        (by regs_simp []) ?_ ?_
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨a10, a12, a13, a14, a15⟩ := hr
        simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15,
          ProofLib.State.readReg64_writeVReg128]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        simp [hi.1, hi.2]
      · regs_simp []
        rw [← hvn', ofInt_pm, hNCb, hV3, hneg']
        cases (B1 == 45#8) <;> rfl
      · regs_simp []
        rw [hE2v, hc3]
        have := hdg; simp only [dg] at this
        simp only [BitVec.reduceAdd, BitVec.reduceShiftLeft, BitVec.reduceSetWidth, BitVec.reduceToNat,
          Nat.reduceMod]
        bv_decide
    · have h2' : isDigit c2 = false := by simpa using h2
      have hdg : dg c1.toBitVec = true ∧ dg c2.toBitVec = false :=
        ⟨by rw [← hd1']; exact h1, by rw [← hd2']; exact h2'⟩
      have hvn' : VB.toNat = decVal rd ds 2 := by rw [hvn]; simp [h1, h2']
      have hE2v : BitVec.truncate 32 E2 = 1#32 := by
        have := hdg; simp only [dg] at this; bv_decide
      have hfe : fastExp rd sig ebase x = (if isTerminator (rd (ds + 2)) then
          .el sig (if b1 == 0x2d then ebase - (decVal rd ds 2 : Int) else ebase + (decVal rd ds 2 : Int))
            (ds + 2) else .fail) := by
        unfold fastExp
        simp only [hb1, hds, hc0, hc1, hc2, hc3, hc0d, h1, h2', Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ite_false, ite_true, Bool.and_false, Bool.false_and, Bool.and_self]
        rfl
      refine hnum _ (ds + 2) hfe (by omega) (by omega) (by split <;> omega) (by split <;> omega) _
        (by simp [BitVec.add_assoc]) ⟨by simp [hrun], by simp, ?_, ?_⟩
        (by regs_simp []) ?_ ?_
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨a10, a12, a13, a14, a15⟩ := hr
        simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15,
          ProofLib.State.readReg64_writeVReg128]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        simp [hi.1, hi.2]
      · regs_simp []
        rw [← hvn', ofInt_pm, hNCb, hV3, hneg']
        cases (B1 == 45#8) <;> rfl
      · regs_simp []
        rw [hE2v, hc2]
        have := hdg; simp only [dg] at this
        simp only [BitVec.reduceAdd, BitVec.reduceShiftLeft, BitVec.reduceSetWidth, BitVec.reduceToNat,
          Nat.reduceMod]
        bv_decide
  · have h1' : isDigit c1 = false := by simpa using h1
    have hdg : dg c1.toBitVec = false := by rw [← hd1']; exact h1'
    have hvn' : VB.toNat = decVal rd ds 1 := by rw [hvn]; simp [h1']
    have hE2v : BitVec.truncate 32 E2 = 0#32 := by
      have := hdg; simp only [dg] at this; bv_decide
    have hfe : fastExp rd sig ebase x = (if isTerminator (rd (ds + 1)) then
        .el sig (if b1 == 0x2d then ebase - (decVal rd ds 1 : Int) else ebase + (decVal rd ds 1 : Int))
          (ds + 1) else .fail) := by
      unfold fastExp
      simp only [hb1, hds, hc0, hc1, hc2, hc3, hc0d, h1', Bool.not_true, Bool.not_false,
        Bool.false_eq_true, ite_false, ite_true, Bool.and_false, Bool.false_and, Bool.and_self]
      all_goals rfl
    refine hnum _ (ds + 1) hfe (by omega) (by omega) (by split <;> omega) (by split <;> omega) _
      (by simp [BitVec.add_assoc]) ⟨by simp [hrun], by simp, ?_, ?_⟩
      (by regs_simp []) ?_ ?_
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a10, a12, a13, a14, a15⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15,
        ProofLib.State.readReg64_writeVReg128]
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
      simp [hi.1, hi.2]
    · regs_simp []
      rw [← hvn', ofInt_pm, hNCb, hV3, hneg']
      cases (B1 == 45#8) <;> rfl
    · regs_simp []
      rw [hE2v, hc1]
      have := hdg; simp only [dg] at this
      simp only [BitVec.reduceAdd, BitVec.reduceShiftLeft, BitVec.reduceSetWidth, BitVec.reduceToNat,
        Nat.reduceMod]
      bv_decide

end SimdJson.Stage2
