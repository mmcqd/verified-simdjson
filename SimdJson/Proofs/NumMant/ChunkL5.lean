import SimdJson.Proofs.NumMant.ChunkL3
import SimdJson.Proofs.NumMant.Madd

/-!
# Number mantissa, long integer path: the scalar end (`umaddl`, `mul x23`, `ubfx`, `madd x22`)
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.NeonSteps (lane64)

theorem chunkL5 {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k ob t50 : BitVec 64) (s : State) (V4 V5 : BitVec 128) (buf : BitVec 64) (D n lo hi : Nat)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 14#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.fmovGprVec true 1#2 0#2 6#3 4#5 15#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) = some (.fmovGprVec true 1#2 0#2 6#3 5#5 14#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 15#5) 32 63))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.dataProc3 .W64 .UMADDL (.gpr 15#5) (.gpr 15#5) (.gpr 21#5) (.gpr 10#5)))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.dataProc3 .W64 .MADD (.gpr 14#5) (.gpr 14#5) (.gpr 23#5) .xzr))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.bitfield .W64 .UBFM (.gpr 14#5) (.gpr 14#5) 32 47))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.dataProc3 .W64 .MADD (.gpr 14#5) (.gpr 14#5) (.gpr 22#5) (.gpr 15#5)))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) = some (.b ob))
    (hob : base + (k + 32#64) + ob = t50)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 n)
    (hx12 : s.readReg64 .x12 = buf + BitVec.ofNat 64 D)
    (hx21 : s.readReg64 .x21 = 100000000#64) (c22 c23 : BitVec 64)
    (hx22 : s.readReg64 .x22 = c22) (hx23 : s.readReg64 .x23 = c23)
    (hc22 : c22 = 10000000000000000#64) (hc23 : c23 = 0x00000001000a0064#64)
    (hv4 : s.readVReg128 4#5 = V4) (hv5 : s.readVReg128 5#5 = V5)
    (hlo : (lane64 V4 0).toNat % 2 ^ 32 * 10 ^ 8 + (lane64 V4 0).toNat / 2 ^ 32 = lo)
    (hhi : ((lane64 V5 0 * 0x00000001000a0064#64) >>> 32) &&& 0xffff#64 = BitVec.ofNat 64 hi)
    (hnext : ∀ s' : State, s'.pc = t50 → s'.status = .Running → s'.sp = s.sp →
      s'.readReg64 .x14 = BitVec.ofNat 64 (hi * 10000000000000000 + lo) →
      s'.readReg64 .x12 = buf + BitVec.ofNat 64 (D + n) →
      (∀ r : Reg, r ∉ [Reg.x10, .x12, .x14, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  wp_step
  refine SimdJson.Stage2.step_fmovXD_at (a := V4) (by simp [BitVec.add_assoc])
    (by simp [hrun]) hf1 rfl (by simp [hv4]) rfl ?_
  refine SimdJson.Stage2.step_fmovXD_at (a := V5) (by simp [BitVec.add_assoc])
    (by simp [hrun]) hf2 rfl (by simp [hv5]) (by rw [BitVec.add_assoc]) ?_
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
  wp_step
  have hval : lane64 V4 0 >>> 32 +
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (lane64 V4 0)) * 100000000#64 +
        BitVec.ofNat 64 hi * 10000000000000000#64) =
      BitVec.ofNat 64 (hi * 10000000000000000 + lo) := by
    rw [← BitVec.add_assoc]
    exact madd_val _ _ lo hi (umaddl_val _ _ hlo) rfl
  refine hnext _ (by simp) (by simp [hrun]) (by simp) (by regs_simp []; exact hval)
    (by simp [BitVec.ofNat_add]) ?_
    (by intro i; simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [show ¬ r = Reg.gpr 10#5 from hr.1, show ¬ r = Reg.gpr 12#5 from hr.2.1,
    show ¬ r = Reg.gpr 14#5 from hr.2.2.1, show ¬ r = Reg.gpr 15#5 from hr.2.2.2]

end SimdJson.Stage2.NumMant
