import SimdJson.Proofs.NumMant.Umaddl

/-!
# Number mantissa: the end of the short conversion (`add x12`, `fmov`, `lsr`, `umaddl`)
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.NeonSteps (lane64)

theorem chunkE3 {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k : BitVec 64) (s : State) (V : BitVec 128) (buf : BitVec 64) (D K v : Nat)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 14#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.fmovGprVec true 1#2 0#2 6#3 4#5 14#5))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 14#5) 32 63))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.dataProc3 .W64 .UMADDL (.gpr 14#5) (.gpr 14#5) (.gpr 21#5) (.gpr 10#5)))
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 K)
    (hx12 : s.readReg64 .x12 = buf + BitVec.ofNat 64 D)
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hv4 : s.readVReg128 4#5 = V)
    (hval : (lane64 V 0).toNat % 2 ^ 32 * 10 ^ 8 + (lane64 V 0).toNat / 2 ^ 32 = v)
    (hnext : ∀ s' : State, s'.pc = base + (k + 16#64) → s'.status = .Running → s'.sp = s.sp →
      s'.readReg64 .x14 = BitVec.ofNat 64 v →
      s'.readReg64 .x12 = buf + BitVec.ofNat 64 (D + K) →
      (∀ r : Reg, r ∉ [Reg.x10, .x12, .x14] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  wp_step
  refine SimdJson.Stage2.step_fmovXD_at (a := V) (by simp [BitVec.add_assoc])
    (by simp [hrun]) hf1 rfl (by simp [hv4]) rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  rw [umaddl_val _ _ hval]
  refine hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) (by simp)
    (by simp [BitVec.ofNat_add, hx12, BitVec.add_assoc]) ?_ (by intro i; simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  simp [show ¬ r = Reg.gpr 10#5 from hr.1, show ¬ r = Reg.gpr 12#5 from hr.2.1,
    show ¬ r = Reg.gpr 14#5 from hr.2.2]

end SimdJson.Stage2.NumMant
