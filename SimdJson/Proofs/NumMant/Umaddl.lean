import SimdJson.Proofs.NumMant.ChunkE2

namespace SimdJson.Stage2.NumMant

open SimdJson.Proofs.NeonSteps (lane64)

theorem umaddl_val (L : BitVec 64) (v : Nat)
    (h : L.toNat % 2 ^ 32 * 10 ^ 8 + L.toNat / 2 ^ 32 = v) :
    L >>> 32 + BitVec.zeroExtend 64 (BitVec.truncate 32 L) * 100000000#64 = BitVec.ofNat 64 v := by
  apply BitVec.eq_of_toNat_eq
  subst h
  have hL := L.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have ht : (BitVec.truncate 32 L).toNat = L.toNat % 2 ^ 32 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [ht]
  generalize L.toNat = l at *
  have ha : l % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  have hb : l / 2 ^ 32 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 32), ← Nat.pow_add]; exact hL
  generalize l % 2 ^ 32 = a at *
  generalize l / 2 ^ 32 = b at *
  have e1 : (100000000 : Nat) % 2 ^ 64 = 100000000 := Nat.mod_eq_of_lt (by omega)
  have e2 : (10 : Nat) ^ 8 = 100000000 := by decide
  rw [e1, e2, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a * 100000000 < 2 ^ 64 by omega), Nat.add_comm]

end SimdJson.Stage2.NumMant
