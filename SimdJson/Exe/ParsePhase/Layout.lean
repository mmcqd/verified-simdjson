import SimdJson.Exe.Interface

/-!
# Parse phase: the work area's size (pure)

`workBytes n = 23 n + 8 (n / 64) + 224`, rounded up to a page: `workPages n`. The register
computation at `.Lexe_parse` gives exactly that (`pp_pages_bv`), and the buffer plus the work
area fit in `memoryNeeded n` (`pp_oom_bound`).
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Generated

def workBytes (n : Nat) : Nat := 23 * n + 8 * (n / 64) + 224

def workPages (n : Nat) : Nat := (workBytes n + 4095) / 4096 * 4096

theorem pp_lsr6 (n : Nat) (hn : n < 2 ^ 31) :
    BitVec.ofNat 64 n >>> 6 = BitVec.ofNat 64 (n / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem pp_pages_bv (n : Nat) (hn : n < 2 ^ 31) :
    (BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 2 + BitVec.ofNat 64 n <<< 1 +
        BitVec.ofNat 64 n + BitVec.ofNat 64 n >>> 6 <<< 3 + 4319#64 &&& -4096#64) =
      BitVec.ofNat 64 (workPages n) := by
  rw [pp_lsr6 n hn]
  have hx : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hy : (BitVec.ofNat 64 (n / 64)).toNat = n / 64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsum : (BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 2 + BitVec.ofNat 64 n <<< 1 +
      BitVec.ofNat 64 n + BitVec.ofNat 64 (n / 64) <<< 3 + 4319#64).toNat =
      workBytes n + 4095 := by
    generalize BitVec.ofNat 64 n = X at hx
    generalize BitVec.ofNat 64 (n / 64) = Y at hy
    unfold workBytes
    bv_omega
  apply BitVec.eq_of_toNat_eq
  rw [show (-4096#64 : BitVec 64) = 0xfffffffffffff000#64 from rfl, pageMask_toNat, hsum,
    BitVec.toNat_ofNat]
  unfold workPages workBytes
  rw [Nat.mod_eq_of_lt (by omega)]

theorem pp_oom_bound (n : Nat) (hn : n < 2 ^ 31) :
    bufferSize n + workPages n ≤ memoryNeeded n := by
  unfold bufferSize workPages workBytes memoryNeeded
  rw [if_pos (by unfold inputLimit; omega)]
  omega

end SimdJson.Exe.ParsePhase
