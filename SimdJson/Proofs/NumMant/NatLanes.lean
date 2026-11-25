import SimdJson.Proofs.NumMant.Consts

/-!
# Number mantissa: lanes as natural numbers
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib
open SimdJson.Proofs.NeonSteps (lane8 lane32 lane64)

/-- Byte lane `k` as a number. -/
def n8 (v : BitVec 128) (k : Nat) : Nat := v.toNat / 2 ^ (8 * k) % 256
/-- Halfword lane `k` as a number. -/
def n16 (v : BitVec 128) (k : Nat) : Nat := v.toNat / 2 ^ (16 * k) % 65536
/-- Word lane `k` as a number. -/
def n32 (v : BitVec 128) (k : Nat) : Nat := v.toNat / 2 ^ (32 * k) % 2 ^ 32

theorem lane8_toNat (v : BitVec 128) (i : Fin 16) : (lane8 v i).toNat = n8 v i.val := by
  simp only [lane8, n8, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_comm i.val 8]

theorem lane16_toNat (v : BitVec 128) (i : Fin 8) : (lane16 v i).toNat = n16 v i.val := by
  simp only [lane16, n16, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_comm i.val 16]

theorem lane32_toNat (v : BitVec 128) (i : Fin 4) : (lane32 v i).toNat = n32 v i.val := by
  simp only [lane32, n32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_comm i.val 32]

theorem n8_lt (v : BitVec 128) (k : Nat) : n8 v k < 256 := Nat.mod_lt _ (by decide)
theorem n16_lt (v : BitVec 128) (k : Nat) : n16 v k < 65536 := Nat.mod_lt _ (by decide)
theorem n32_lt (v : BitVec 128) (k : Nat) : n32 v k < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem n8_mul16 (a b : BitVec 128) (i : Nat) (hi : i < 16) :
    n8 (mulV 8 a b) i = n8 a i * n8 b i % 256 := by
  have h := lane8_mul16 a b ⟨i, hi⟩
  simp only [lane8_toNat] at h
  exact h

theorem n16_mul8h (a b : BitVec 128) (i : Nat) (hi : i < 8) :
    n16 (mulV 16 a b) i = n16 a i * n16 b i % 65536 := by
  have h := lane16_mul8h a b ⟨i, hi⟩
  simp only [lane16_toNat] at h
  exact h

theorem n32_mul4s (a b : BitVec 128) (i : Nat) (hi : i < 4) :
    n32 (mulV 32 a b) i = n32 a i * n32 b i % 2 ^ 32 := by
  have h := lane32_mul4s a b ⟨i, hi⟩
  simp only [lane32_toNat] at h
  exact h

theorem n16_uaddlp8 (v : BitVec 128) (j : Nat) (hj : j < 8) :
    n16 (uaddlp 8 v) j = n8 v (2 * j) + n8 v (2 * j + 1) := by
  have h := lane16_uaddlp8 v ⟨j, hj⟩
  have h2 := congrArg BitVec.toNat h
  rw [lane16_toNat, BitVec.toNat_add] at h2
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, lane8_toNat] at h2
  have := n8_lt v (2 * j)
  have := n8_lt v (2 * j + 1)
  rw [h2]
  simp only [Nat.mod_eq_of_lt (show n8 v (2 * j) < 2 ^ 16 by omega),
    Nat.mod_eq_of_lt (show n8 v (2 * j + 1) < 2 ^ 16 by omega)]
  omega

theorem n32_uaddlp16 (v : BitVec 128) (j : Nat) (hj : j < 4) :
    n32 (uaddlp 16 v) j = n16 v (2 * j) + n16 v (2 * j + 1) := by
  have h := lane32_uaddlp16 v ⟨j, hj⟩
  have h2 := congrArg BitVec.toNat h
  rw [lane32_toNat, BitVec.toNat_add] at h2
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, lane16_toNat] at h2
  have := n16_lt v (2 * j)
  have := n16_lt v (2 * j + 1)
  rw [h2]
  simp only [Nat.mod_eq_of_lt (show n16 v (2 * j) < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show n16 v (2 * j + 1) < 2 ^ 32 by omega)]
  omega

theorem n32_addp4_0 (v : BitVec 128) : n32 (addp4 v v) 0 = (n32 v 0 + n32 v 1) % 2 ^ 32 := by
  have h := congrArg BitVec.toNat (lane32_addp4_0 v)
  rw [BitVec.toNat_add] at h
  simpa only [lane32_toNat, Fin.val_zero, fv4_1, fv4_2, fv4_3] using h

theorem n32_addp4_1 (v : BitVec 128) : n32 (addp4 v v) 1 = (n32 v 2 + n32 v 3) % 2 ^ 32 := by
  have h := congrArg BitVec.toNat (lane32_addp4_1 v)
  rw [BitVec.toNat_add] at h
  simpa only [lane32_toNat, Fin.val_zero, fv4_1, fv4_2, fv4_3] using h

theorem lane64_zero_toNat (v : BitVec 128) :
    (lane64 v 0).toNat = n32 v 0 + 2 ^ 32 * n32 v 1 := by
  rw [SimdJson.Proofs.NeonSteps.lane64_zero]
  simp only [n32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one, Nat.mul_one, Nat.reducePow]
  omega

end SimdJson.Stage2.NumMant
