import SimdJson.Proofs.NumMant.Steps

/-!
# Number mantissa: the entry and the short integer path of `NUMBER` (array site)
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte digitRun decVal digitVal digitLanes nibbleMask
  fastMant Mant)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (lane8 lane64 splat8 tbl16 add16)

set_option linter.literalFetch false

/-- What the number code may change: `x10 … x15`, the flags and `v0 … v7`. -/
def NumKeeps (s s' : State) : Prop :=
  s'.status = .Running ∧ s'.sp = s.sp ∧
  (∀ r : Reg, r ∉ [Reg.x10, .x11, .x12, .x13, .x14, .x15] → s'.readReg64 r = s.readReg64 r) ∧
  (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i)

/-- Where the digits start: after an optional `-`. -/
def digStart (rd : Nat → UInt8) (p : Nat) : Nat := if rd p == 0x2d then p + 1 else p

/-- `x11`: `1` after a `-`, else `0`. -/
def negBit (rd : Nat → UInt8) (p : Nat) : BitVec 64 := if rd p == 0x2d then 1#64 else 0#64

theorem beq_toBitVec (b c : UInt8) : (b == c) = decide (b.toBitVec = c.toBitVec) := by
  by_cases h : b = c
  · subst h; simp
  · have : b.toBitVec ≠ c.toBitVec := fun e => h (UInt8.toBitVec_inj.mp e)
    simp [h, this]

theorem neg_sel (b : UInt8) :
    (if (BitVec.zeroExtend 32 b.toBitVec != 45#32) = true then 0#64 else 1#64) =
      if (b == 0x2d) = true then 1#64 else 0#64 := by
  rw [beq_toBitVec]
  generalize b.toBitVec = x
  by_cases h : x = 0x2d#8
  · subst h; decide
  · have : (BitVec.zeroExtend 32 x != 45#32) = true := by
      simp only [bne_iff_ne, ne_eq]; intro e; apply h; bv_decide
    rw [if_pos this]
    simp only [show (0x2d : UInt8).toBitVec = 45#8 from rfl, h, decide_false, Bool.false_eq_true,
      ite_false]

/-- Chunk A (`add x12, x0, x9; cmp w10, #'-'; cset x11, eq; add x12, x12, x11`). -/
theorem chunkA {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k : BitVec 64) (s : State) (rd : Nat → UInt8) (buf : BitVec 64) (p : Nat)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 0#5) (.gpr 9#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 45#12 false))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.condSelect .W64 .CSINC (.gpr 11#5) .xzr .xzr .NE))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 11#5) .LSL 0))
    (hx0 : s.readReg64 .x0 = buf) (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx10 : s.readReg64 .x10 = (rd p).toBitVec.zeroExtend 64)
    (hnext : ∀ s' : State, s'.pc = base + (k + 16#64) → s'.status = .Running →
      s'.sp = s.sp → s'.readReg64 .x11 = negBit rd p →
      s'.readReg64 .x12 = buf + BitVec.ofNat 64 (digStart rd p) →
      (∀ r : Reg, r ∉ [Reg.x11, .x12] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  sym_block
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_block
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [neg_sel]
  refine hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) ?_ ?_ ?_ (by intro i; simp)
  · regs_simp []
    rfl
  · regs_simp []
    unfold digStart
    split
    · rw [BitVec.ofNat_add, BitVec.add_assoc]
    · simp
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.1,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ hr.2]

/-- Chunk B (`ldr q0, [x12]; ldrb w10, [x12]; sub.16b v2, v0, v16; cmhs.16b v4, v2, v17;
    shrn.8b v4, v4, #4; fmov x13, d4`). -/
theorem chunkB {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (D : Nat)
    (hwf : c.WellFormed) (hD : D + 16 ≤ c.input.size + 64)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.ldrSimd .Q128 0#5 (.Offset (.gpr 12#5) 0#64)))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 12#5) 0#64)))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.simdThreeSame true true 0#2 16#5 16#5 0#5 2#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.simdThreeSame true true 0#2 17#5 7#5 2#5 4#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.simdImmShift false false 1#4 4#3 16#5 4#5 4#5))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 4#5 13#5))
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hv16 : s.readVReg128 16#5 = splat8 0x30#8) (hv17 : s.readVReg128 17#5 = splat8 10#8)
    (hnext : ∀ s' : State, s'.pc = base + (k + 24#64) → s'.status = .Running →
      s'.sp = s.sp →
      s'.readReg64 .x13 = BitVec.ofNat 64 (nibbleMask (numRd c) D) →
      s'.readReg64 .x10 = (numRd c D).toBitVec.zeroExtend 64 →
      s'.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) D) →
      (∀ r : Reg, r ∉ [Reg.x10, .x13] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have hl1 := load_rd64 base c entry d D hwf (by omega)
  have hl2 := load_rd64 base c entry d (D + 8) hwf (by omega)
  have hb := load_pad8 base c entry d D hwf (by omega)
  rw [← BitVec.add_zero (c.buf + BitVec.ofNat 64 D)] at hl1 hb
  rw [show c.buf + BitVec.ofNat 64 (D + 8) = c.buf + BitVec.ofNat 64 D + 0#64 + 8#64 by
    rw [BitVec.ofNat_add, BitVec.add_zero, BitVec.add_assoc]] at hl2
  refine step_ldrq_off hpc hrun hf0 hx12 hl1 hl2 rfl ?_
  refine step_ldrb_off (by simp) (by simp [hrun]) hf1 (by simp [hx12]) hb
    (by rw [BitVec.add_assoc]) ?_
  refine step_vreg_at (by simp) (by simp [hrun]) hf2 (fun svc => exec_sub16 svc _ _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine step_cmhs16_at (by simp) (by simp [hrun]) hf3 rfl rfl (by rw [BitVec.add_assoc]) ?_
  refine step_vreg_at (by simp) (by simp [hrun]) hf4 (fun svc => exec_shrn4 svc _ _ _)
    (by rw [BitVec.add_assoc]) ?_
  refine step_fmovXD_at (by simp) (by simp [hrun]) hf5 rfl rfl (by rw [BitVec.add_assoc]) ?_
  refine hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) ?_ ?_ ?_ ?_ ?_ <;>
    simp [hv16, hv17]
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact mask_eq (numRd c) D
  · simp only [Nat.add_assoc, Nat.reduceAdd]
    exact digits_eq (numRd c) D
  · intro r h1 h2
    have h1' : ¬ r = Reg.gpr 10#5 := h1
    have h2' : ¬ r = Reg.gpr 13#5 := h2
    simp [h1', h2']
  · intro i hi
    have h4 : i ≠ 4#5 := by intro e; subst e; simp at hi
    have h2 : i ≠ 2#5 := by intro e; subst e; simp at hi
    have h0 : i ≠ 0#5 := by intro e; subst e; simp at hi
    simp [h4, h2, h0]

end SimdJson.Stage2.NumMant
