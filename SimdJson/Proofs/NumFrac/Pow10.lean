import SimdJson.Proofs.NumTail.Table

/-!
# Number mantissa, short fraction path: `ldr d1, [x15, x13, lsl #3]` from `pow10_f64`

`x15 = tables + 1024`, `x13 = fl`: the load reads `double(10^fl)` (`pow10Double fl`).
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Format.Stage2Tables (pow10Double byteAt wordByte)

theorem nf_byteAt_pow10 (f k : Nat) (hf : f < 16) (hk : k < 8) :
    byteAt (1024 + 8 * f + k) = wordByte (pow10Double f) k := by
  unfold byteAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]
  rw [show (1024 + 8 * f + k - 1024) / 8 = f by omega, show (1024 + 8 * f + k - 1024) % 8 = k by omega]

/-- **`double(10^f)` from the table**, `f < 16`. -/
theorem nf_load_pow10 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (f : Nat)
    (hf : f < 16) :
    SepLoad64 (c.tables + 1024#64 + (BitVec.ofNat 64 f <<< 3)) (LiveMemory base c entry d)
      (BitVec.ofNat 64 (pow10Double f)) := by
  have ha : c.tables + 1024#64 + (BitVec.ofNat 64 f <<< 3) =
      c.tables + BitVec.ofNat 64 (1024 + 8 * f) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [ha]
  refine nt_load_table_word base c entry d _ _ (by simp [Stage2Tables.size]; omega) ?_
  intro k hk
  exact nf_byteAt_pow10 f k hf hk

/-- `ldr dt, [xn, xm, lsl #3]`. -/
theorem nf_step_ldrd_lsl3 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a b : BitVec 64} {vt rn rm : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldrSimd .D64 vt (.RegOffset (.gpr rn) (.gpr rm) .UXTX 3)))
    (hrn : s.readReg64 (.gpr rn) = a) (hrm : s.readReg64 (.gpr rm) = b)
    (hload : SepLoad64 (a + (b <<< 3)) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 vt (v.zeroExtend 128)).setPC (base + k'))
      P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldrSimd64 (ea := a + (b <<< 3)) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn, hrm, extendVal]) hload ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

end SimdJson.Stage2.NumFrac
