import SimdJson.Proofs.NumMant.EntryArr
import SimdJson.Proofs.NumMant.Madd

/-!
# Number mantissa, long fraction path: the scalar end
(`add x12, x12, x15; neg x13, x13; fmov x14, d4; fmov x10, d5; lsr x15, x14, #32;
umaddl x14, w14, w21, x15; mul x10, x10, x23; ubfx x10, x10, #32, #16; madd x14, x10, x22, x14;
ldrb w10, [x12]`)
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Proofs.NeonSteps (lane64)

set_option linter.literalFetch false

theorem nf_chunkF5 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (V4 V5 : BitVec 128)
    (D m f lo hi : Nat) (hwf : c.WellFormed) (hq : D + m < c.input.size + 64)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 15#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.addSubShift .W64 .SUB (.gpr 13#5) .xzr (.gpr 13#5) .LSL 0))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 4#5 14#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 5#5 10#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 14#5) 32 63))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.dataProc3 .W64 .UMADDL (.gpr 14#5) (.gpr 14#5) (.gpr 21#5) (.gpr 15#5)))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.dataProc3 .W64 .MADD (.gpr 10#5) (.gpr 10#5) (.gpr 23#5) .xzr))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 10#5) 32 47))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.dataProc3 .W64 .MADD (.gpr 14#5) (.gpr 10#5) (.gpr 22#5) (.gpr 14#5)))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 12#5) 0#64)))
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hx15 : s.readReg64 .x15 = BitVec.ofNat 64 m)
    (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 f)
    (hx21 : s.readReg64 .x21 = 100000000#64) (c22 c23 : BitVec 64)
    (hx22 : s.readReg64 .x22 = c22) (hx23 : s.readReg64 .x23 = c23)
    (hc22 : c22 = 10000000000000000#64) (hc23 : c23 = 0x00000001000a0064#64)
    (hv4 : s.readVReg128 4#5 = V4) (hv5 : s.readVReg128 5#5 = V5)
    (hlo : (lane64 V4 0).toNat % 2 ^ 32 * 10 ^ 8 + (lane64 V4 0).toNat / 2 ^ 32 = lo)
    (hhi : ((lane64 V5 0 * 0x00000001000a0064#64) >>> 32) &&& 0xffff#64 = BitVec.ofNat 64 hi)
    (hnext : ∀ s' : State, s'.pc = base + (k + 40#64) → s'.status = .Running → s'.sp = s.sp →
      s'.readReg64 .x14 = BitVec.ofNat 64 (hi * 10000000000000000 + lo) →
      s'.readReg64 .x13 = BitVec.ofInt 64 (-(f : Int)) →
      s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (D + m) →
      s'.readReg64 .x10 = (numRd c (D + m)).toBitVec.zeroExtend 64 →
      (∀ r : Reg, r ∉ [Reg.x10, .x12, .x13, .x14, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  refine SimdJson.Stage2.step_fmovXD_at (a := V4) (by simp [BitVec.add_assoc])
    (by simp [hrun]) hf2 rfl (by simp [hv4]) (by rw [BitVec.add_assoc]) ?_
  refine SimdJson.Stage2.step_fmovXD_at (a := V5) (by simp [BitVec.add_assoc])
    (by simp [hrun]) hf3 rfl (by simp [hv5]) (by rw [BitVec.add_assoc]) ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hval : lane64 V4 0 >>> 32 +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (lane64 V4 0)) * 100000000#64 +
        BitVec.ofNat 64 hi * 10000000000000000#64) =
      BitVec.ofNat 64 (hi * 10000000000000000 + lo) := by
    rw [← BitVec.add_assoc]
    exact madd_val _ _ lo hi (umaddl_val _ _ hlo) rfl
  have hneg : -BitVec.ofNat 64 f = BitVec.ofInt 64 (-(f : Int)) := by
    rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]
  rw [hval, hneg]
  have hl := load_pad8 base c entry d (D + m) hwf hq
  rw [BitVec.ofNat_add] at hl
  refine step_ldrb_off (a := c.buf + (BitVec.ofNat 64 D + BitVec.ofNat 64 m)) (by simp)
    (by simp [hrun]) hf9 (by simp) (by rw [BitVec.add_zero]; exact hl) rfl ?_
  refine hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) (by simp) (by simp)
    (by simp [BitVec.ofNat_add]) (by simp) ?_ (by intro i; simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [show ¬ r = Reg.gpr 10#5 from hr.1, show ¬ r = Reg.gpr 12#5 from hr.2.1,
    show ¬ r = Reg.gpr 13#5 from hr.2.2.1, show ¬ r = Reg.gpr 14#5 from hr.2.2.2.1,
    show ¬ r = Reg.gpr 15#5 from hr.2.2.2.2]

end SimdJson.Stage2.NumFrac
