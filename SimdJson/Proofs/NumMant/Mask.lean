import SimdJson.Proofs.NumMant.Digits

/-!
# Number mantissa: the nibble mask (`cmhs`, `shrn #4`, `fmov`)
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib SimdJson.Spec
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes nibbleMask)
open SimdJson.Proofs.NeonSteps (lane8 lane64 splat8 eq_of_lane8_eq)

theorem isDigit_iff (b : UInt8) : isDigit b = true ↔ (b.toBitVec - 0x30#8).toNat < 10 := by
  have hb := b.toNat_lt
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le,
    BitVec.toNat_sub, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]
  simp only [show (0x30 : UInt8).toNat = 48 from rfl, show (0x39 : UInt8).toNat = 57 from rfl]
  omega

/-- `cmhs.16b v4, v2, v17`: lane `i` is `0` at a digit and `0xff` elsewhere. -/
theorem lane8_cmhs (rd : Nat → UInt8) (d : Nat) (i : Fin 16) :
    lane8 (cmhs16 (sub16 (ldVec rd d) (splat8 0x30#8)) (splat8 10#8)) i =
      if isDigit (rd (d + i.val)) = true then 0#8 else 0xff#8 := by
  unfold cmhs16
  rw [SimdJson.Proofs.NeonSteps.lane8_zipSimdLanes, lane8_digits,
    SimdJson.Proofs.NeonSteps.lane8_splat8]
  generalize hx : (rd (d + i.val)).toBitVec - 0x30#8 = x
  have hiff := isDigit_iff (rd (d + i.val))
  rw [hx] at hiff
  by_cases h : isDigit (rd (d + i.val)) = true
  · rw [if_pos h]
    have h' : x < 10#8 := by rw [BitVec.lt_def]; exact hiff.mp h
    bv_decide
  · rw [if_neg h]
    have h' : ¬ x < 10#8 := by rw [BitVec.lt_def]; exact fun e => h (hiff.mpr e)
    bv_decide

/-- The mask `x13` (`shrn.8b #4` then `fmov x13, d4`) is `nibbleMask rd d`. -/
theorem mask_eq (rd : Nat → UInt8) (d : Nat) :
    lane64 (shrn4 (cmhs16 (sub16 (ldVec rd d) (splat8 0x30#8)) (splat8 10#8))) 0 =
      BitVec.ofNat 64 (nibbleMask rd d) := by
  have hc := lane8_cmhs rd d
  rw [lane64_shrn4]
  simp only [lane16_eq8, hc, Fin.val_zero, fv8_1, fv8_2, fv8_3, fv8_4, fv8_5, fv8_6, fv8_7,
    Nat.reduceMul, Nat.reduceAdd, Nat.mul_zero, Nat.zero_add]
  simp only [nibbleMask, List.range, List.range.loop, List.foldr, Nat.add_zero, Nat.mul_zero,
    BitVec.ofNat_add, BitVec.ofNat_mul, apply_ite (BitVec.ofNat 64)]
  generalize isDigit (rd d) = c0
  generalize isDigit (rd (d + 1)) = c1
  generalize isDigit (rd (d + 2)) = c2
  generalize isDigit (rd (d + 3)) = c3
  generalize isDigit (rd (d + 4)) = c4
  generalize isDigit (rd (d + 5)) = c5
  generalize isDigit (rd (d + 6)) = c6
  generalize isDigit (rd (d + 7)) = c7
  generalize isDigit (rd (d + 8)) = c8
  generalize isDigit (rd (d + 9)) = c9
  generalize isDigit (rd (d + 10)) = c10
  generalize isDigit (rd (d + 11)) = c11
  generalize isDigit (rd (d + 12)) = c12
  generalize isDigit (rd (d + 13)) = c13
  generalize isDigit (rd (d + 14)) = c14
  generalize isDigit (rd (d + 15)) = c15
  bv_decide

end SimdJson.Stage2.NumMant
