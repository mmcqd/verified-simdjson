import SimdJson.Proofs.NumMant.ChunkL1

/-!
# Number mantissa, long integer path: the length of the second run and the `generic` exits
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte digitRun decVal digitVal digitLanes nibbleMask
  fastMant Mant)

set_option linter.literalFetch false

theorem chunkL2 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k o1 o2 o3 t9 : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (D : Nat)
    (hwf : c.WellFormed) (hD : D + 32 ≤ c.input.size + 64)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) = some (.cbz .W64 false (.gpr 13#5) o1))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.dataProc1 .W64 .RBIT (.gpr 14#5) (.gpr 13#5)))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.dataProc1 .W64 .CLZ (.gpr 14#5) (.gpr 14#5)))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.bitfield .W64 .UBFM (.gpr 14#5) (.gpr 14#5) 2 63))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.addSubImm .W32 .ADD (.gpr 14#5) (.gpr 14#5) 16#12 false))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.ldr .W32 .B8 false (.gpr 13#5) (.RegOffset (.gpr 12#5) (.gpr 14#5) .UXTX 0)))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 13#5) 46#12 false))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) = some (.bCond .EQ o2))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 14#5) 18#12 false))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) = some (.bCond .HI o3))
    (ht1 : base + k + o1 = t9) (ht2 : base + (k + 28#64) + o2 = t9)
    (ht3 : base + (k + 36#64) + o3 = t9)
    (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 (nibbleMask (numRd c) (D + 16)))
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hgen : ∀ s' : State, s'.pc = t9 → s'.status = .Running → s'.sp = s.sp →
      (digitRun (numRd c) (D + 16) 16 = 16 ∨
        numRd c (D + 16 + digitRun (numRd c) (D + 16) 16) = 0x2e ∨
        2 < digitRun (numRd c) (D + 16) 16) →
      (∀ r : Reg, r ∉ [Reg.x13, .x14] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hnext : ∀ s' : State, s'.pc = base + (k + 40#64) → s'.status = .Running → s'.sp = s.sp →
      digitRun (numRd c) (D + 16) 16 ≤ 2 →
      numRd c (D + 16 + digitRun (numRd c) (D + 16) 16) ≠ 0x2e →
      s'.readReg64 .x14 = BitVec.ofNat 64 (16 + digitRun (numRd c) (D + 16) 16) →
      s'.readReg64 .x13 = (numRd c (D + 16 + digitRun (numRd c) (D + 16) 16)).toBitVec.zeroExtend 64 →
      (∀ r : Reg, r ∉ [Reg.x13, .x14] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  wp_step
  have hz := mask_zero_iff (numRd c) (D + 16)
  by_cases h16 : digitRun (numRd c) (D + 16) 16 = 16
  · rw [if_pos (by simp [hz.mpr h16])]
    exact hgen _ (by simp) (by simp [hrun]) (by simp) (Or.inl h16) (by intro r _; simp) (by simp)
  rw [if_neg (by simp only [beq_iff_eq]; exact fun e => h16 (hz.mp e))]
  have hlt : digitRun (numRd c) (D + 16) 16 < 16 := by
    have := digitRun_le (numRd c) (D + 16) 16; omega
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  rw [rbit_clz_mask _ _ hlt]
  generalize hK : digitRun (numRd c) (D + 16) 16 = K at hlt h16 hgen hnext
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
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hq]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hq32]
  have hzt : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (16 + K))) =
      BitVec.ofNat 64 (16 + K) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hzt]
  have hl := load_pad8 base c entry d (D + (16 + K)) hwf (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hl
  refine step_ldrb_reg (by simp) (by simp [hrun]) hf5 (by regs_simp [hx12]) (by regs_simp [])
    hl rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  rw [show D + (16 + K) = D + 16 + K by omega]
  have hframe : ∀ (t : State) (v13 v14 : BitVec 64) (ps : PState) (pc : BitVec 64),
      t = (((s.writeReg64 (Reg.gpr 14#5) v14).writeReg64 (Reg.gpr 13#5) v13).setPState ps).setPC pc →
      ∀ r : Reg, r ∉ [Reg.x13, .x14] → t.readReg64 r = s.readReg64 r := by
    intro t v13 v14 ps pc ht r hr
    subst ht
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [show ¬ r = Reg.gpr 13#5 from hr.1, show ¬ r = Reg.gpr 14#5 from hr.2]
  by_cases hdot : numRd c (D + 16 + K) = 0x2e
  · rw [if_pos ((zext_eq46 _).mpr hdot)]
    exact hgen _ (by simp) (by simp [hrun]) (by simp) (Or.inr (Or.inl hdot))
      (hframe _ _ _ _ _ rfl) (by intro i; simp)
  rw [if_neg (fun e => hdot ((zext_eq46 _).mp e))]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  have hult : (18#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 (16 + K))) = decide (2 < K) := by
    simp only [BitVec.ult, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    congr 1
    apply propext
    constructor <;> intro h <;> omega
  rw [hult]
  by_cases h2 : 2 < K
  · rw [if_pos (by simpa using h2)]
    exact hgen _ (by simp) (by simp [hrun]) (by simp) (Or.inr (Or.inr h2))
      (hframe _ _ _ _ _ rfl) (by intro i; simp)
  rw [if_neg (by simpa using h2)]
  exact hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) (by omega) hdot
    (by simp) (by simp) (hframe _ _ _ _ _ rfl) (by intro i; simp)

end SimdJson.Stage2.NumMant
