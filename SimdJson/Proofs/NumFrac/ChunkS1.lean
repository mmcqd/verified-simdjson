import SimdJson.Proofs.NumFrac.Nibs
import SimdJson.Proofs.NumMant.EntryArr

/-!
# Number mantissa, short fraction path: the fraction length (`lsr`, `lsl`, `lsr`, `cbz`,
`rbit`, `clz`, `lsr`, `cbz`)
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun nibbleMask)

set_option linter.literalFetch false

theorem nf_chunkS1 {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k o41 ofl t41 tfail : BitVec 64) (s : State) (rd : Nat → UInt8) (D il : Nat)
    (hil : il < 16)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.bitfield .W64 .UBFM (.gpr 15#5) (.gpr 13#5) 4 63))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.bitfield .W64 .UBFM (.gpr 13#5) (.gpr 14#5) 62 61))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.dataProc2 .W64 .LSRV (.gpr 15#5) (.gpr 15#5) (.gpr 13#5)))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) = some (.cbz .W64 false (.gpr 15#5) o41))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.dataProc1 .W64 .RBIT (.gpr 15#5) (.gpr 15#5)))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.dataProc1 .W64 .CLZ (.gpr 15#5) (.gpr 15#5)))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.bitfield .W64 .UBFM (.gpr 13#5) (.gpr 15#5) 2 63))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) = some (.cbz .W64 false (.gpr 13#5) ofl))
    (ht41 : base + (k + 12#64) + o41 = t41) (htf : base + (k + 28#64) + ofl = tfail)
    (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 (nibbleMask rd D))
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (h41 : ∀ s' : State, s'.pc = t41 → s'.status = .Running → s'.sp = s.sp →
      digitRun rd (D + il + 1) (15 - il) = 15 - il →
      (∀ r : Reg, r ∉ [Reg.x13, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post)
    (hfail : ∀ s' : State, s'.pc = tfail → s'.status = .Running → s'.sp = s.sp →
      digitRun rd (D + il + 1) (15 - il) < 15 - il → digitRun rd (D + il + 1) (15 - il) = 0 →
      (∀ r : Reg, r ∉ [Reg.x13, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post)
    (hnext : ∀ s' : State, s'.pc = base + (k + 32#64) → s'.status = .Running → s'.sp = s.sp →
      digitRun rd (D + il + 1) (15 - il) < 15 - il → 1 ≤ digitRun rd (D + il + 1) (15 - il) →
      s'.readReg64 .x13 = BitVec.ofNat 64 (digitRun rd (D + il + 1) (15 - il)) →
      (∀ r : Reg, r ∉ [Reg.x13, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i, s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsh : BitVec.ofNat 64 (nibbleMask rd D) >>> 4 >>> ((BitVec.ofNat 64 il <<< 2).toNat % 64) =
      BitVec.ofNat 64 (nibs rd (D + il + 1) (15 - il)) := by
    have h4 : (BitVec.ofNat 64 il <<< 2).toNat % 64 = 4 * il := by
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    rw [h4, ← nf_shift_val rd D il hil]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans
      (Nat.div_le_self _ _) (Nat.div_le_self _ _)) (BitVec.isLt _))]
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hsh]
  generalize hN : nibs rd (D + il + 1) (15 - il) = N at *
  have hzi := nibs_zero_iff rd (D + il + 1) (15 - il)
  rw [hN] at hzi
  wp_step
  by_cases h0 : N = 0
  · subst h0
    rw [if_pos (by decide)]
    exact h41 _ (by simp [ht41]) (by simp [hrun]) (by simp) (hzi.mp rfl) (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [show ¬ r = Reg.gpr 13#5 from hr.1, show ¬ r = Reg.gpr 15#5 from hr.2])
      (by intro i; simp)
  rw [if_neg (by simp only [beq_iff_eq]; intro e; exact h0 (by
    have := congrArg BitVec.toNat e
    have hlt := nibs_lt rd (D + il + 1) (15 - il)
    have h16 : 16 ^ (15 - il) ≤ 16 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at this
    rw [hN] at hlt
    rw [Nat.mod_eq_of_lt (by have : (16 : Nat) ^ 16 = 2 ^ 64 := by decide
                             omega)] at this
    exact this))]
  have hlt : digitRun rd (D + il + 1) (15 - il) < 15 - il := by
    have := digitRun_le rd (D + il + 1) (15 - il)
    have := fun e => h0 (hzi.mpr e)
    omega
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← hN, nf_rbit_clz rd _ _ (by omega) hlt]
  generalize hK : digitRun rd (D + il + 1) (15 - il) = K at hlt hfail hnext
  have hq : BitVec.ofNat 64 (4 * K) >>> 2 = BitVec.ofNat 64 K := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd, hq]
  have hframe : ∀ (v13 v15 : BitVec 64) (pc : BitVec 64) (r : Reg), r ∉ [Reg.x13, .x15] →
      (((s.writeReg64 (Reg.gpr 15#5) v15).writeReg64 (Reg.gpr 13#5) v13).setPC pc).readReg64 r
        = s.readReg64 r := by
    intro v13 v15 pc r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [show ¬ r = Reg.gpr 13#5 from hr.1, show ¬ r = Reg.gpr 15#5 from hr.2]
  have hK16 : K < 16 := by omega
  wp_step
  by_cases hK0 : K = 0
  · subst hK0
    rw [if_pos (by decide)]
    exact hfail _ (by simp [htf]) (by simp [hrun]) (by simp) hlt rfl
      (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [show ¬ r = Reg.gpr 13#5 from hr.1, show ¬ r = Reg.gpr 15#5 from hr.2]) (by intro i; simp)
  rw [if_neg (by
    simp only [beq_iff_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega)]
  exact hnext _ (by simp [BitVec.add_assoc]) (by simp [hrun]) (by simp) hlt (by omega) (by simp)
    (by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [show ¬ r = Reg.gpr 13#5 from hr.1, show ¬ r = Reg.gpr 15#5 from hr.2]) (by intro i; simp)

end SimdJson.Stage2.NumFrac
