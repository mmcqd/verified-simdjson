import SimdJson.Model.Stage2Number

/-!
# Number tails: the arithmetic of the exponent parser

The parser tests digits with `sub …, #0x30; cmp …, #9` and accumulates the value of at most
three digits in a 32-bit register; here are bit-vector forms of `isDigit` and of that value, and
their `Nat` readings (`decVal`).
-/

namespace SimdJson.Stage2

open SimdJson.Spec (isDigit)
open SimdJson.Model.Stage2 (decVal digitVal)

/-- A digit byte, as a bit-vector test. -/
def dg (v : BitVec 8) : Bool := (48#8).ule v && v.ule 57#8

theorem isDigit_dg (b : UInt8) : isDigit b = dg b.toBitVec := by
  unfold isDigit dg
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.ule, UInt8.le_iff_toNat_le]
  rfl

/-- The value of the exponent digits at `c0 c1 c2` (one, two or three of them). -/
def valBV (c0 c1 c2 : BitVec 8) : BitVec 32 :=
  if !dg c1 then c0.zeroExtend 32 - 48#32
  else if !dg c2 then (c0.zeroExtend 32 - 48#32) * 10#32 + (c1.zeroExtend 32 - 48#32)
  else ((c0.zeroExtend 32 - 48#32) * 10#32 + (c1.zeroExtend 32 - 48#32)) * 10#32 +
    (c2.zeroExtend 32 - 48#32)

theorem decVal_one (rd : Nat → UInt8) (a : Nat) : decVal rd a 1 = digitVal (rd a) := by
  simp [decVal, List.range_succ]

theorem decVal_two (rd : Nat → UInt8) (a : Nat) :
    decVal rd a 2 = digitVal (rd a) * 10 + digitVal (rd (a + 1)) := by
  simp [decVal, List.range_succ]

theorem decVal_three (rd : Nat → UInt8) (a : Nat) :
    decVal rd a 3 = (digitVal (rd a) * 10 + digitVal (rd (a + 1))) * 10 + digitVal (rd (a + 2)) := by
  simp [decVal, List.range_succ]

theorem digitVal_bv (b : UInt8) (h : isDigit b = true) :
    (b.toBitVec.zeroExtend 32 - 48#32).toNat = digitVal b ∧ digitVal b ≤ 9 := by
  rw [isDigit_dg] at h
  unfold dg at h
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at h
  have hb : b.toBitVec.toNat = b.toNat := rfl
  unfold digitVal
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_sub, BitVec.toNat_setWidth]
  simp only [BitVec.toNat_ofNat]
  omega

/-- **The exponent value** read as a number: `decVal` of the `n` digits. -/
theorem valBV_toNat (rd : Nat → UInt8) (a : Nat) (h0 : isDigit (rd a) = true) :
    (valBV (rd a).toBitVec (rd (a + 1)).toBitVec (rd (a + 2)).toBitVec).toNat =
      decVal rd a (if !isDigit (rd (a + 1)) then 1 else if !isDigit (rd (a + 2)) then 2 else 3) ∧
    decVal rd a (if !isDigit (rd (a + 1)) then 1 else if !isDigit (rd (a + 2)) then 2 else 3) ≤ 999 := by
  obtain ⟨e0, b0⟩ := digitVal_bv _ h0
  unfold valBV
  rw [← isDigit_dg, ← isDigit_dg]
  by_cases h1 : isDigit (rd (a + 1)) = true
  · obtain ⟨e1, b1⟩ := digitVal_bv _ h1
    by_cases h2 : isDigit (rd (a + 2)) = true
    · obtain ⟨e2, b2⟩ := digitVal_bv _ h2
      simp only [h1, h2, Bool.not_true, Bool.false_eq_true, ite_false, decVal_three]
      rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_mul, e0, e1, e2]
      simp only [BitVec.toNat_ofNat]
      omega
    · simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true,
        decVal_two]
      rw [BitVec.toNat_add, BitVec.toNat_mul, e0, e1]
      simp only [BitVec.toNat_ofNat]
      omega
  · simp only [Bool.not_eq_true] at h1
    simp only [h1, Bool.not_false, ite_true, decVal_one]
    omega

end SimdJson.Stage2
