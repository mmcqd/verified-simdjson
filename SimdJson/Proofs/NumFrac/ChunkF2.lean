import SimdJson.Proofs.NumMant.EntryArr

/-!
# Number mantissa, long fraction path: the end of the digits and the length checks
(`rbit; clz; lsr #2; add #16; cmp w10, #'0'; mov w10, #20; cinc; cmp w15, w10; b.hi 9f;
sub w13, w15, w14; sub w13, w13, #1; cbz w13, .Lfail`)
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun nibbleMask)

set_option linter.literalFetch false

theorem nf_chunkF2 {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k o9 ofl t9 tfail : BitVec 64) (s : State) (rd : Nat → UInt8) (D il : Nat)
    (hil : il < 16) (hlt : digitRun rd (D + 16) 16 < 16)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.dataProc1 .W64 .RBIT (.gpr 15#5) (.gpr 15#5)))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.dataProc1 .W64 .CLZ (.gpr 15#5) (.gpr 15#5)))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 15#5) 2 63))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.addSubImm .W32 .ADD (.gpr 15#5) (.gpr 15#5) 16#12 false))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 48#12 false))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.moveWide .W32 .MOVZ (.gpr 10#5) 20#16 0))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.condSelect .W32 .CSINC (.gpr 10#5) (.gpr 10#5) (.gpr 10#5) .NE))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.addSubShift .W32 .SUBS .xzr (.gpr 15#5) (.gpr 10#5) .LSL 0))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) = some (.bCond .HI o9))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.addSubShift .W32 .SUB (.gpr 13#5) (.gpr 15#5) (.gpr 14#5) .LSL 0))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.addSubImm .W32 .SUB (.gpr 13#5) (.gpr 13#5) 1#12 false))
    (hf11 : (machineCode base).fetch (base + (k + 44#64)) = some (.cbz .W32 false (.gpr 13#5) ofl))
    (ht9 : base + (k + 32#64) + o9 = t9) (htf : base + (k + 44#64) + ofl = tfail)
    (hx15 : s.readReg64 .x15 = BitVec.ofNat 64 (nibbleMask rd (D + 16)))
    (hx10 : s.readReg64 .x10 = (rd D).toBitVec.zeroExtend 64)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (hgen : ∀ s' : State, s'.pc = t9 → s'.status = .Running → s'.sp = s.sp →
      (if rd D = 0x30 then 21 else 20) < 16 + digitRun rd (D + 16) 16 →
      (∀ r : Reg, r ∉ [Reg.x10, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post)
    (hfail : ∀ s' : State, s'.pc = tfail → s'.status = .Running → s'.sp = s.sp →
      ¬ (if rd D = 0x30 then 21 else 20) < 16 + digitRun rd (D + 16) 16 →
      16 + digitRun rd (D + 16) 16 - il - 1 = 0 →
      (∀ r : Reg, r ∉ [Reg.x10, .x13, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post)
    (hnext : ∀ s' : State, s'.pc = base + (k + 48#64) → s'.status = .Running → s'.sp = s.sp →
      ¬ (if rd D = 0x30 then 21 else 20) < 16 + digitRun rd (D + 16) 16 →
      16 + digitRun rd (D + 16) 16 - il - 1 ≠ 0 →
      s'.readReg64 .x15 = BitVec.ofNat 64 (16 + digitRun rd (D + 16) 16) →
      s'.readReg64 .x13 = BitVec.ofNat 64 (16 + digitRun rd (D + 16) 16 - il - 1) →
      (∀ r : Reg, r ∉ [Reg.x10, .x13, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [rbit_clz_mask _ _ hlt]
  generalize hK : digitRun rd (D + 16) 16 = K at hlt hgen hfail hnext
  have hq : BitVec.ofNat 64 (4 * K) >>> 2 = BitVec.ofNat 64 K := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hq32 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 K) + 16#32) =
      BitVec.ofNat 64 (16 + K) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hq]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hq32]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hzt : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (16 + K))) =
      BitVec.ofNat 64 (16 + K) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hM : (if (BitVec.zeroExtend 32 (rd D).toBitVec != 48#32) = true then 20#64 else 21#64) =
      BitVec.ofNat 64 (if rd D = 0x30 then 21 else 20) := by
    by_cases h0 : rd D = 0x30
    · rw [if_pos h0, if_neg (by simp only [bne, Bool.not_eq_true']; simpa using (zext_eq48 _).mpr h0)]
    · rw [if_neg h0, if_pos (by
        simp only [bne, Bool.not_eq_true', Bool.not_eq_eq_eq_not, Bool.not_true]
        cases h : (BitVec.zeroExtend 32 (rd D).toBitVec == 48#32)
        · rfl
        · exact absurd ((zext_eq48 _).mp h) h0)]
  rw [hzt, hM]
  generalize hMd : (if rd D = 0x30 then 21 else 20) = M at hgen hfail hnext
  have hM2 : M = 20 ∨ M = 21 := by
    rw [← hMd]; split <;> simp
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  have hult : (BitVec.truncate 32 (BitVec.ofNat 64 M)).ult
      (BitVec.truncate 32 (BitVec.ofNat 64 (16 + K))) = decide (M < 16 + K) := by
    simp only [BitVec.ult, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    congr 1
    apply propext
    constructor <;> intro h <;> omega
  rw [hult]
  by_cases hg : M < 16 + K
  · rw [if_pos (by simpa using hg)]
    exact hgen _ (by simp [ht9]) (by simp [hrun]) (by simp) hg (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [show ¬ r = Reg.gpr 10#5 from hr.1, show ¬ r = Reg.gpr 15#5 from hr.2])
      (by intro i; simp)
  rw [if_neg (by simpa using hg)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h13 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (16 + K)) -
      BitVec.truncate 32 (BitVec.ofNat 64 il) - 1#32) = BitVec.ofNat 64 (16 + K - il - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega
  rw [h13]
  wp_step
  have hz32 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (16 + K - il - 1))) ==
      0#64) = decide (16 + K - il - 1 = 0) := by
    by_cases h : 16 + K - il - 1 = 0
    · rw [h]; decide
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
      omega
  rw [hz32]
  have hfr : ∀ r : Reg, r ∉ [Reg.x10, .x13, .x15] → ∀ (ps : PState) (pc : BitVec 64),
      (((((s.writeReg64 (Reg.gpr 15#5) (BitVec.ofNat 64 (16 + K))).writeReg64 (Reg.gpr 10#5)
        (BitVec.ofNat 64 M)).writeReg64 (Reg.gpr 13#5) (BitVec.ofNat 64 (16 + K - il - 1))).setPState
        ps).setPC pc).readReg64 r = s.readReg64 r := by
    intro r hr ps pc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [show ¬ r = Reg.gpr 10#5 from hr.1, show ¬ r = Reg.gpr 13#5 from hr.2.1,
      show ¬ r = Reg.gpr 15#5 from hr.2.2]
  by_cases hf : 16 + K - il - 1 = 0
  · rw [if_pos (by simpa using hf)]
    exact hfail _ (by simp [htf]) (by simp [hrun]) (by simp) hg hf (fun r hr => hfr r hr _ _)
      (by intro i; simp)
  rw [if_neg (by simpa using hf)]
  exact hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) hg hf (by simp) (by simp)
    (fun r hr => hfr r hr _ _) (by intro i; simp)

end SimdJson.Stage2.NumFrac
