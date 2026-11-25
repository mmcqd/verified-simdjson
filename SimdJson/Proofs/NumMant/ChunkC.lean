import SimdJson.Proofs.NumMant.EntryA

/-!
# Number mantissa: routing after the nibble mask (`cbz`, `rbit`, `clz`, leading zero, `.`)
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte digitRun decVal digitVal digitLanes nibbleMask
  fastMant Mant)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem rbit_clz_mask (rd : Nat → UInt8) (D : Nat) (h : digitRun rd D 16 < 16) :
    (BitVec.ofNat 64 (nibbleMask rd D)).reverse.clz = BitVec.ofNat 64 (4 * digitRun rd D 16) := by
  rw [← reverseBits_eq_reverse, ← ofNat_countLeadingZeros64, mask_ctz _ _ h]

theorem zext_eq48 (b : UInt8) :
    (BitVec.zeroExtend 32 b.toBitVec == 48#32) = true ↔ b = 0x30 := by
  constructor
  · intro h
    simp only [beq_iff_eq] at h
    apply UInt8.toBitVec_inj.mp
    show b.toBitVec = 48#8
    bv_decide
  · intro h; subst h; decide

theorem zext_eq46 (b : UInt8) :
    (BitVec.zeroExtend 32 b.toBitVec == 46#32) = true ↔ b = 0x2e := by
  constructor
  · intro h
    simp only [beq_iff_eq] at h
    apply UInt8.toBitVec_inj.mp
    show b.toBitVec = 46#8
    bv_decide
  · intro h; subst h; decide

theorem chunkC {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k o91 ofl1 ofl2 o4 t91 tfail t4 : BitVec 64) (c : Call) (entry : State) (d : Data)
    (s : State) (D : Nat)
    (hwf : c.WellFormed) (hD : D + 16 ≤ c.input.size + 64)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) = some (.cbz .W64 false (.gpr 13#5) o91))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.dataProc1 .W64 .RBIT (.gpr 14#5) (.gpr 13#5)))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.dataProc1 .W64 .CLZ (.gpr 14#5) (.gpr 14#5)))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) = some (.cbz .W64 false (.gpr 14#5) ofl1))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.bitfield .W64 .UBFM (.gpr 14#5) (.gpr 14#5) 2 63))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 48#12 false))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.condCompareImm .W32 true (.gpr 14#5) 1#5 0#4 .EQ))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) = some (.bCond .HI ofl2))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.ldr .W32 .B8 false (.gpr 15#5) (.RegOffset (.gpr 12#5) (.gpr 14#5) .UXTX 0)))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 15#5) 46#12 false))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) = some (.bCond .EQ o4))
    (ht91 : base + k + o91 = t91) (htf1 : base + (k + 12#64) + ofl1 = tfail)
    (htf2 : base + (k + 28#64) + ofl2 = tfail) (ht4 : base + (k + 40#64) + o4 = t4)
    (hx10 : s.readReg64 .x10 = (numRd c D).toBitVec.zeroExtend 64)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 (nibbleMask (numRd c) D))
    (h91 : ∀ s' : State, s'.pc = t91 → s'.status = .Running → s'.sp = s.sp →
      digitRun (numRd c) D 16 = 16 →
      (∀ r : Reg, s'.readReg64 r = s.readReg64 r) → (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfail : ∀ s' : State, s'.pc = tfail → s'.status = .Running → s'.sp = s.sp →
      digitRun (numRd c) D 16 < 16 → (digitRun (numRd c) D 16 = 0 ∨ (numRd c D = 0x30 ∧ 1 < digitRun (numRd c) D 16)) →
      (∀ r : Reg, r ∉ [Reg.x14, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hmore : ∀ s' : State, ∀ b : Bool, s'.pc = (if b then t4 else base + (k + 44#64)) →
      s'.status = .Running → s'.sp = s.sp →
      1 ≤ digitRun (numRd c) D 16 → digitRun (numRd c) D 16 < 16 →
      (numRd c D = 0x30 → digitRun (numRd c) D 16 = 1) →
      (b = true ↔ numRd c (D + digitRun (numRd c) D 16) = 0x2e) →
      s'.readReg64 .x14 = BitVec.ofNat 64 (digitRun (numRd c) D 16) →
      s'.readReg64 .x15 = (numRd c (D + digitRun (numRd c) D 16)).toBitVec.zeroExtend 64 →
      (∀ r : Reg, r ∉ [Reg.x14, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  wp_step
  have hz := mask_zero_iff (numRd c) D
  by_cases h16 : digitRun (numRd c) D 16 = 16
  · rw [if_pos (by simp [hz.mpr h16])]
    exact h91 _ (by simp) (by simp [hrun]) (by simp) h16 (by simp) (by simp)
  rw [if_neg (by simp only [beq_iff_eq]; exact fun e => h16 (hz.mp e))]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hlt : digitRun (numRd c) D 16 < 16 := by
    have := digitRun_le (numRd c) D 16; omega
  rw [rbit_clz_mask _ _ hlt]
  generalize hK : digitRun (numRd c) D 16 = K at hlt h16 hfail hmore
  wp_step
  by_cases hK0 : K = 0
  · subst hK0
    rw [if_pos (by decide)]
    exact hfail _ (by simp) (by simp [hrun]) (by simp) hlt (Or.inl rfl)
      (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.1]) (by intro i; simp)
  rw [if_neg (by
    simp only [beq_iff_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega)]
  have hq : BitVec.ofNat 64 (4 * K) >>> 2 = BitVec.ofNat 64 K := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have hq32 : BitVec.truncate 32 (BitVec.ofNat 64 K) = BitVec.ofNat 32 K := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hq, hq32]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hq, hq32]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hq, hq32]
  wp_step
  have hhi : ConditionHolds CondCode.HI { } = false := by decide
  have hc : (if (BitVec.zeroExtend 32 (numRd c D).toBitVec == 48#32) = true then
      (1#32).ult (BitVec.ofNat 32 K) else ConditionHolds CondCode.HI { }) =
      decide (numRd c D = 0x30 ∧ 1 < K) := by
    by_cases h0 : numRd c D = 0x30
    · rw [if_pos ((zext_eq48 _).mpr h0)]
      simp only [BitVec.ult, BitVec.toNat_ofNat, h0, true_and]
      congr 1
      apply propext
      constructor <;> intro h <;> omega
    · rw [if_neg (fun e => h0 ((zext_eq48 _).mp e)), hhi]
      simp [h0]
  rw [hc]
  by_cases hfz : numRd c D = 0x30 ∧ 1 < K
  · rw [if_pos (decide_eq_true hfz)]
    exact hfail _ (by simp) (by simp [hrun]) (by simp) hlt (Or.inr hfz)
      (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.1]) (by intro i; simp)
  have hnd : decide (numRd c D = 0x30 ∧ 1 < K) = false := by simpa using hfz
  simp only [hnd, Bool.false_eq_true, ite_false, BitVec.add_assoc, BitVec.reduceAdd]
  have hl := load_pad8 base c entry d (D + K) hwf (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hl
  refine step_ldrb_reg (by simp) (by simp [hrun]) hf8 (by regs_simp [hx12]) (by regs_simp [])
    hl rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  refine hmore _ _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) (by omega) hlt
    (fun h0 => by
      have h1 : ¬ 1 < K := fun h => hfz ⟨h0, h⟩
      omega) (zext_eq46 _) (by regs_simp []) (by regs_simp []) ?_ (by intro i; simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.1, Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2]