import SimdJson.Proofs.NumMant.Umaddl

namespace SimdJson.Stage2.NumMant

/-- `madd x14, x14, x22, x15` with `x22 = 10^16`. -/
theorem madd_val (A H : BitVec 64) (lo hi : Nat) (hA : A = BitVec.ofNat 64 lo)
    (hH : H = BitVec.ofNat 64 hi) :
    A + H * 10000000000000000#64 = BitVec.ofNat 64 (hi * 10000000000000000 + lo) := by
  subst hA hH
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm]

end SimdJson.Stage2.NumMant
