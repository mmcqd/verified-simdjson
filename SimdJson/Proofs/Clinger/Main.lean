import SimdJson.Proofs.Clinger.Div
import SimdJson.Model.Stage2Number

/-!
# Clinger's fast path under the ISA model

`clinger_core`: `ucvtf` of a significand `sig < 10^14` divided (`fdiv`) by the table's
`double(10^f)` (`1 ≤ f ≤ 13`) is the double nearest `sig / 10^f`.
-/

namespace SimdJson.Proofs.Clinger

open Arm64 SimdJson.Format SimdJson.Proofs.Float

/-- The thirteen table entries used are the exact doubles of `10^f` (checked by the kernel). -/
theorem pow10_table :
    (List.range 13).all (fun i => Stage2Tables.pow10Double (i + 1) == exactBits (10 ^ (i + 1))) = true := by
  decide +kernel

theorem pow10_eq {f : Nat} (h1 : 1 ≤ f) (h2 : f ≤ 13) :
    Stage2Tables.pow10Double f = exactBits (10 ^ f) := by
  have := List.all_eq_true.1 pow10_table (f - 1) (List.mem_range.2 (by omega))
  rw [show f - 1 + 1 = f by omega] at this
  exact beq_iff_eq.1 this

theorem toNat64 {R : Nat} (h : R < 2 ^ 64) :
    @BitVec.toNat fpFormat64.width (BitVec.ofNat fpFormat64.width R) = R := by
  rw [BitVec.toNat_ofNat, show fpFormat64.width = 64 from rfl, Nat.mod_eq_of_lt h]

/-- `ucvtf` of a positive integer below `2^53` is exact. -/
theorem ucvtf_exact (x : BitVec 64) {n : Nat} (hx : x.toNat = n) (h0 : 0 < n) (h1 : n < 2 ^ 53) :
    evalFixedToFp64_64 true 0 x = BitVec.ofNat 64 (exactBits n) := by
  have hlt := exactBits_lt h0 h1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx0 : (x == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h; rw [h] at hx; simp at hx; omega
  have hI : -Int.ofNat 0 = 0 := rfl
  unfold evalFixedToFp64_64 fixedToFp
  rw [hx0]
  simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_true, Bool.false_and, hI]
  rw [hx, rd_exact h0 h1]
  exact toNat64 (by omega)

theorem packZero64 : fpFormat64.packZero false = 0 := by
  unfold FpFormat.packZero; rw [packNat64 (by decide) (by decide)]

theorem unpack_zero (x : BitVec 64) (hx : x.toNat = 0) : fpFormat64.unpackFp x = .zero false := by
  have hraw : fpFormat64.unpackRaw 0 = (false, 0, 0) := by
    have := unpackRaw64 (e := 0) (fr := 0) (by omega) (by omega)
    rwa [Nat.zero_mul, Nat.add_zero] at this
  have ht : @BitVec.toNat fpFormat64.width x = 0 := hx
  have hmax : fpFormat64.maxExp = 2047 := by
    rw [FpFormat.maxExp, fpFormat64, Nat.one_shiftLeft]; rfl
  have e1 : ((0 : Nat) == 2047) = false := rfl
  unfold FpFormat.unpackFp
  simp only [ht, hraw, hmax, e1, Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.and_self,
    ite_true]

theorem ucvtf_zero (x : BitVec 64) (hx : x.toNat = 0) : (evalFixedToFp64_64 true 0 x).toNat = 0 := by
  have hx0 : (x == 0#64) = true := beq_iff_eq.2 (BitVec.eq_of_toNat_eq (by rw [hx]; rfl))
  unfold evalFixedToFp64_64 fixedToFp
  rw [hx0]
  simp only [ite_true]
  rw [packZero64]
  exact toNat64 (by decide)

theorem fpDiv_zero (x y : BitVec 64) {m : Nat} {e : Int} (hx : x.toNat = 0)
    (hy : fpFormat64.unpackFp y = .finite false m e) (hmy : y.msb = false) :
    (fpDiv64 x y).toNat = 0 := by
  have hx' := unpack_zero x hx
  have hmx : x.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hx]; decide
  have hmx' : @BitVec.msb fpFormat64.width x = false := hmx
  have hmy' : @BitVec.msb fpFormat64.width y = false := hmy
  unfold fpDiv64 fpDiv processNaNs2
  simp only [hx', hy, hmx', hmy', bne_self_eq_false]
  rw [packZero64]
  exact toNat64 (by decide)

theorem clingerBits_of {sig f v : Nat} (h0 : 0 < sig)
    (hb : binary64Bits sig (10 ^ f) = some v) (hv : v < 2 ^ 64) :
    SimdJson.Model.Stage2.clingerBits sig f = v := by
  unfold SimdJson.Model.Stage2.clingerBits SimdJson.Model.Stage2.nearestBits decimalToBinary64
  have hn : (sig == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  have e1 : (-(f : Int)).toNat = 0 := by omega
  have e2 : (-(-(f : Int))).toNat = f := by omega
  simp only [hn, Bool.false_eq_true, ite_false, e1, e2, Nat.pow_zero, Nat.mul_one, hb,
    Option.map_some, Option.getD_some, Nat.zero_add]
  exact UInt64.toNat_ofNat_of_lt' hv

theorem clinger_core (sig f : Nat) (hs : sig < 10 ^ 14) (hf1 : 1 ≤ f) (hf2 : f ≤ 13) :
    (fpDiv64 (evalFixedToFp64_64 true 0 (BitVec.ofNat 64 sig))
      (BitVec.ofNat 64 (Stage2Tables.pow10Double f))).toNat =
      SimdJson.Model.Stage2.clingerBits sig f := by
  have h14 : (10 : Nat) ^ 14 < 2 ^ 53 := by decide
  have hp0 : 0 < 10 ^ f := Nat.pow_pos (by decide)
  have hp1 : 10 ^ f < 2 ^ 53 :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : f ≤ 14)) h14
  rw [pow10_eq hf1 hf2]
  rcases Nat.eq_zero_or_pos sig with h0 | h0
  · subst h0
    have hu : (evalFixedToFp64_64 true 0 (BitVec.ofNat 64 0)).toNat = 0 :=
      ucvtf_zero _ (by rw [BitVec.toNat_ofNat])
    rw [fpDiv_zero _ _ hu (unpack_exact hp0 hp1) (msb64 (exactBits_lt hp0 hp1))]
    unfold SimdJson.Model.Stage2.clingerBits SimdJson.Model.Stage2.nearestBits decimalToBinary64
    rfl
  · have hsig : sig < 2 ^ 53 := by omega
    rw [ucvtf_exact _ (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)) h0 hsig]
    have hd := div_exact h0 hsig hp0 hp1
    have hv := BitVec.isLt (fpDiv64 (BitVec.ofNat 64 (exactBits sig))
      (BitVec.ofNat 64 (exactBits (10 ^ f))))
    generalize (fpDiv64 (BitVec.ofNat 64 (exactBits sig))
      (BitVec.ofNat 64 (exactBits (10 ^ f)))).toNat = v at hv hd ⊢
    exact (clingerBits_of h0 hd.symm hv).symm

end SimdJson.Proofs.Clinger
