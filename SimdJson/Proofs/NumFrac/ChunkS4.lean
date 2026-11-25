import SimdJson.Proofs.NumMant.EntryArr

/-!
# Number mantissa, fraction paths: the end of the short conversion
(`add x12, x12, x15; fmov x14, d4; lsr x15, x14, #32; umaddl x14, w14, w21, x15;
ldrb w10, [x12]`)
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Proofs.NeonSteps (lane64)

set_option linter.literalFetch false

theorem nf_chunkS4 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base k : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (V : BitVec 128)
    (D m v : Nat) (hwf : c.WellFormed) (hq : D + m < c.input.size + 64)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 15#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 4#5 14#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 14#5) 32 63))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.dataProc3 .W64 .UMADDL (.gpr 14#5) (.gpr 14#5) (.gpr 21#5) (.gpr 15#5)))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.Offset (.gpr 12#5) 0#64)))
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hx15 : s.readReg64 .x15 = BitVec.ofNat 64 m)
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hv4 : s.readVReg128 4#5 = V)
    (hval : (lane64 V 0).toNat % 2 ^ 32 * 10 ^ 8 + (lane64 V 0).toNat / 2 ^ 32 = v)
    (hnext : ∀ s' : State, s'.pc = base + (k + 20#64) → s'.status = .Running → s'.sp = s.sp →
      s'.readReg64 .x14 = BitVec.ofNat 64 v →
      s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (D + m) →
      s'.readReg64 .x10 = (numRd c (D + m)).toBitVec.zeroExtend 64 →
      (∀ r : Reg, r ∉ [Reg.x10, .x12, .x14, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  wp_step
  refine SimdJson.Stage2.step_fmovXD_at (a := V) (by simp [BitVec.add_assoc])
    (by simp [hrun]) hf1 rfl (by simp [hv4]) rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  rw [umaddl_val _ _ hval]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hl := load_pad8 base c entry d (D + m) hwf hq
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hl
  refine step_ldrb_off (a := c.buf + BitVec.ofNat 64 D + BitVec.ofNat 64 m) (by simp)
    (by simp [hrun]) hf4 (by simp [hx12, hx15, BitVec.add_assoc]) (by rw [BitVec.add_zero]; exact hl) rfl ?_
  refine hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) (by simp) ?_ (by simp) ?_
    (by intro i; simp)
  · simp [hx12, hx15, BitVec.ofNat_add, BitVec.add_assoc]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [show ¬ r = Reg.gpr 10#5 from hr.1, show ¬ r = Reg.gpr 12#5 from hr.2.1,
      show ¬ r = Reg.gpr 14#5 from hr.2.2.1, show ¬ r = Reg.gpr 15#5 from hr.2.2.2]

end SimdJson.Stage2.NumFrac
