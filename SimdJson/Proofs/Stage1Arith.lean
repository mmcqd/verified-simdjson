import SimdJson.Proofs.Stage1Compose

/-!
# Pointer / Length Arithmetic for the Main Loop

Bitvector facts about `len & 63`, `len & ~63`, the loop test `x0 <u x1`, and the block count.
-/

namespace SimdJson.Proofs.Stage1Arith

open SimdJson.Proofs.Stage1Compose

theorem and_not63 (size : Nat) (h : size < 2 ^ 64) :
    BitVec.ofNat 64 size &&& ~~~63#64 = BitVec.ofNat 64 (64 * (size / 64)) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 size &&& ~~~63#64) = (BitVec.ofNat 64 size >>> 6) <<< 6 := by
    bv_decide
  rw [h1]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem and_63 (size : Nat) :
    BitVec.ofNat 64 size &&& 63#64 = BitVec.ofNat 64 (size % 64) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 size &&& 63#64).toNat = (BitVec.ofNat 64 size).toNat % 64 := by
    have : ∀ x : BitVec 64, (x &&& 63#64) = x % 64#64 := by intro x; bv_decide
    rw [this, BitVec.toNat_umod]
    rfl
  rw [h1]
  simp only [BitVec.toNat_ofNat]
  omega

/-- The loop test `cmp x0, x1; b.lo`: with no address wrap, `buf + 64 n <u buf + 64 N` iff
    `n < N`. -/
theorem ult_block_ptr (buf : BitVec 64) (n N : Nat) (h : buf.toNat + 64 * N < 2 ^ 64)
    (hn : n ≤ N) :
    (buf + BitVec.ofNat 64 (64 * n)).ult (buf + BitVec.ofNat 64 (64 * N)) = decide (n < N) := by
  have e1 : (buf + BitVec.ofNat 64 (64 * n)).toNat = buf.toNat + 64 * n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (buf + BitVec.ofNat 64 (64 * N)).toNat = buf.toNat + 64 * N := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [BitVec.ult, e1, e2]
  by_cases hlt : n < N
  · simp [hlt]
  · simp [hlt]

theorem numBlocks_of_dvd (input : ByteArray) (h : input.size % 64 = 0) :
    numBlocks input = input.size / 64 := by
  unfold numBlocks; omega

theorem numBlocks_of_not_dvd (input : ByteArray) (h : input.size % 64 ≠ 0) :
    numBlocks input = input.size / 64 + 1 := by
  unfold numBlocks; omega

end SimdJson.Proofs.Stage1Arith
