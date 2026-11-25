import Arm64.Trusted.ISA.Float
import SimdJson.Proofs.Float.Round
import SimdJson.Format.Stage2Tables

namespace SimdJson.Proofs.Clinger

open Arm64 SimdJson.Format SimdJson.Proofs.Float

theorem packNat64 {e m : Nat} (he : e < 2048) (hm : m < 2 ^ 52) :
    fpFormat64.packNat false e m = e * 2 ^ 52 + m := by
  unfold FpFormat.packNat
  simp only [fpFormat64, Bool.false_eq_true, if_false, Nat.zero_or]
  rw [Nat.mod_eq_of_lt (by simpa using he), Nat.one_shiftLeft, Nat.mod_eq_of_lt hm,
    ← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]

theorem toNat_ofNat_lt {raw : Nat} (h : raw < 2 ^ 64) : (BitVec.ofNat 64 raw).toNat = raw := by
  simp [Nat.mod_eq_of_lt h]

theorem unpackRaw64 {e fr : Nat} (he2 : e ≤ 2046) (hfr : fr < 2 ^ 52) :
    fpFormat64.unpackRaw (e * 2 ^ 52 + fr) = (false, e, fr) := by
  have hlt : e * 2 ^ 52 + fr < 2 ^ 63 := by omega
  have h63 : (e * 2 ^ 52 + fr) >>> (11 + 52) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt
  have h52 : (e * 2 ^ 52 + fr) >>> 52 = e := by
    rw [Nat.shiftRight_eq_div_pow]; omega
  have hm : (e * 2 ^ 52 + fr) % 2 ^ 52 = fr := by omega
  unfold FpFormat.unpackRaw
  simp only [fpFormat64, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, h63, h52, hm,
    Nat.zero_and]
  rw [Nat.mod_eq_of_lt (by omega)]; rfl

theorem unpack64' {e fr : Nat} (x : BitVec fpFormat64.width) (hx : x.toNat = e * 2 ^ 52 + fr)
    (he1 : 1 ≤ e) (he2 : e ≤ 2046) (hfr : fr < 2 ^ 52) :
    fpFormat64.unpackFp x = .finite false (2 ^ 52 + fr) ((e : Int) - 1075) := by
  have hraw := unpackRaw64 he2 hfr
  have hfr2 : 1 <<< 52 ||| fr = 2 ^ 52 + fr := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt hfr 1, Nat.shiftLeft_eq, Nat.one_mul]
  have hmax : fpFormat64.maxExp = 2047 := by
    rw [FpFormat.maxExp, fpFormat64, Nat.one_shiftLeft]; rfl
  have hbias : fpFormat64.bias = 1023 := by
    rw [FpFormat.bias, fpFormat64, Nat.one_shiftLeft]; rfl
  have hfb : fpFormat64.fracBits = 52 := rfl
  have e1 : (e == 2047) = false := by simp; omega
  have e2 : (e == 0) = false := by simp; omega
  unfold FpFormat.unpackFp FpFormat.unpackFinite
  simp only [hx, hraw, hmax, hbias, hfb, e1, e2, hfr2, Bool.false_and, Bool.false_eq_true, ite_false,
    UnpackedFp.finite.injEq, true_and, Int.ofNat_eq_natCast]
  omega

theorem unpack64 {e fr : Nat} (he1 : 1 ≤ e) (he2 : e ≤ 2046) (hfr : fr < 2 ^ 52) :
    fpFormat64.unpackFp (BitVec.ofNat 64 (e * 2 ^ 52 + fr)) =
      .finite false (2 ^ 52 + fr) ((e : Int) - 1075) := by
  have h : (BitVec.ofNat 64 (e * 2 ^ 52 + fr)).toNat = e * 2 ^ 52 + fr := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact unpack64' _ h he1 he2 hfr

theorem msb64 {raw : Nat} (h : raw < 2 ^ 63) : (BitVec.ofNat 64 raw).msb = false := by
  rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem fb64 : fpFormat64.fracBits = 52 := rfl
theorem minExp2_64 : fpFormat64.minExp2 = -1074 := by
  rw [FpFormat.minExp2, FpFormat.bias, fpFormat64, Nat.one_shiftLeft]; rfl
theorem maxExp2_64 : fpFormat64.maxExp2 = 971 := by
  rw [FpFormat.maxExp2, FpFormat.maxExp, FpFormat.bias, fpFormat64, Nat.one_shiftLeft,
    Nat.one_shiftLeft]; rfl

/-- The binary64 bit pattern of a positive integer `n < 2^53` (exactly representable). -/
def exactBits (n : Nat) : Nat :=
  (n.log2 + 1023) * 2 ^ 52 + (n * 2 ^ (52 - n.log2) - 2 ^ 52)

theorem rd_exact {n : Nat} (h0 : 0 < n) (h1 : n < 2 ^ 53) :
    (roundDyadic fpFormat64 .RNE false n 0 false).1 = exactBits n := by
  have ⟨hL1, hL2⟩ := log2_bounds h0
  have hL : n.log2 ≤ 52 := by
    have := Nat.lt_of_le_of_lt hL1 h1
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).1 this)
  have hq1 : 2 ^ 52 ≤ n * 2 ^ (52 - n.log2) := by
    have := Nat.mul_le_mul_right (2 ^ (52 - n.log2)) hL1
    rwa [← Nat.pow_add, show n.log2 + (52 - n.log2) = 52 by omega] at this
  have hq2 : n * 2 ^ (52 - n.log2) < 2 ^ 53 := by
    have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (52 - n.log2))
    rwa [← Nat.pow_add, show n.log2 + 1 + (52 - n.log2) = 53 by omega] at this
  have ht : decide ((0:Int) + Int.ofNat (n.log2 + 1) - Int.ofNat (52 + 1) < -1074) = false := by
    simp only [Int.ofNat_eq_natCast, decide_eq_false_iff_not]; omega
  have hs : (0:Int) - (0 + Int.ofNat (n.log2 + 1) - Int.ofNat (52 + 1)) = ((52 - n.log2 : Nat) : Int) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hov : ((0:Int) + Int.ofNat (n.log2 + 1) - Int.ofNat (52 + 1) > 971) = False := by
    simp only [Int.ofNat_eq_natCast, eq_iff_iff, iff_false]; omega
  have hinc : fpRoundIncrement false .RNE (n <<< (52 - n.log2) &&& 1 != 0) false false = false := by
    simp [fpRoundIncrement]
  unfold roundDyadic
  simp only [fb64, minExp2_64, maxExp2_64, show (n == 0) = false by simp; omega,
    Bool.false_and, Bool.not_false, Bool.false_eq_true, ite_false, ht, hs, Int.toNat_natCast,
    ge_iff_le, Int.natCast_nonneg, ite_true, hinc]
  simp only [Nat.shiftLeft_eq, show ¬ (2 ^ (52 + 1) ≤ n * 2 ^ (52 - n.log2)) by omega, ite_false,
    show ¬ (n * 2 ^ (52 - n.log2) < 2 ^ 52) by omega]
  rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega)]
  have he : ((0:Int) + Int.ofNat (n.log2 + 1) - Int.ofNat (52 + 1) - -1074 + 1).toNat =
      n.log2 + 1023 := by
    simp only [Int.ofNat_eq_natCast]; omega
  simp only [he, Nat.one_mul]
  rw [packNat64 (by omega) (by omega)]
  rfl

theorem unpack_exact {n : Nat} (h0 : 0 < n) (h1 : n < 2 ^ 53) :
    fpFormat64.unpackFp (BitVec.ofNat 64 (exactBits n)) =
      .finite false (n * 2 ^ (52 - n.log2)) ((n.log2 : Int) - 52) := by
  have ⟨hL1, hL2⟩ := log2_bounds h0
  have hL : n.log2 ≤ 52 := by
    have := Nat.lt_of_le_of_lt hL1 h1
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).1 this)
  have hq1 : 2 ^ 52 ≤ n * 2 ^ (52 - n.log2) := by
    have := Nat.mul_le_mul_right (2 ^ (52 - n.log2)) hL1
    rwa [← Nat.pow_add, show n.log2 + (52 - n.log2) = 52 by omega] at this
  have hq2 : n * 2 ^ (52 - n.log2) < 2 ^ 53 := by
    have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (52 - n.log2))
    rwa [← Nat.pow_add, show n.log2 + 1 + (52 - n.log2) = 53 by omega] at this
  unfold exactBits
  rw [unpack64 (by omega) (by omega) (by omega),
    show 2 ^ 52 + (n * 2 ^ (52 - n.log2) - 2 ^ 52) = n * 2 ^ (52 - n.log2) by omega,
    show ((n.log2 + 1023 : Nat) : Int) - 1075 = (n.log2 : Int) - 52 by omega]

theorem exactBits_lt {n : Nat} (h0 : 0 < n) (h1 : n < 2 ^ 53) : exactBits n < 2 ^ 63 := by
  have ⟨hL1, hL2⟩ := log2_bounds h0
  have hL : n.log2 ≤ 52 := by
    have := Nat.lt_of_le_of_lt hL1 h1
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).1 this)
  have hq2 : n * 2 ^ (52 - n.log2) < 2 ^ 53 := by
    have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos (52 - n.log2))
    rwa [← Nat.pow_add, show n.log2 + 1 + (52 - n.log2) = 53 by omega] at this
  unfold exactBits
  omega

theorem roundM_RNE (M : Nat) (t q : Nat) (st tie : Bool)
    (htie : tie = true ↔ (M % 2 = 1 ∧ q % 2 ^ t = 0 ∧ st = false)) :
    (if fpRoundIncrement false .RNE (M / 2 &&& 1 != 0) (M &&& 1 != 0) (q % 2 ^ t != 0 || st) = true
      then M / 2 + 1 else M / 2) = roundM M tie := by
  rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
  unfold fpRoundIncrement roundM
  cases st <;> by_cases hM : M % 2 = 1 <;> by_cases hq : q % 2 ^ t = 0 <;>
    cases tie <;> simp_all <;> (repeat' split) <;> omega

theorem roundM_bounds {M : Nat} (tie : Bool) (h1 : 2 ^ 53 ≤ M) (h2 : M < 2 ^ 54) :
    2 ^ 52 ≤ roundM M tie ∧ roundM M tie ≤ 2 ^ 53 := by
  unfold roundM; split <;> omega

theorem rd_trunc (q : Nat) (E : Int) (t : Nat) (st tie : Bool)
    (h1 : 2 ^ (53 + t) ≤ q) (h2 : q < 2 ^ (54 + t))
    (hk1 : -1074 ≤ E + t + 1) (hk2 : E + t + 1 ≤ 969)
    (htie : tie = true ↔ (q / 2 ^ t % 2 = 1 ∧ q % 2 ^ t = 0 ∧ st = false)) :
    b64pack (E + t + 1) (roundM (q / 2 ^ t) tie) =
      some (roundDyadic fpFormat64 .RNE false q E st).1 := by
  have hlog : q.log2 = 53 + t := (Nat.log2_eq_iff (by have := Nat.two_pow_pos (53 + t); omega)).2
    ⟨h1, by rw [show 53 + t + 1 = 54 + t by omega]; exact h2⟩
  have hM1 : 2 ^ 53 ≤ q / 2 ^ t := by
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos t)).2; rwa [← Nat.pow_add]
  have hM2 : q / 2 ^ t < 2 ^ 54 := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).2
    rw [← Nat.pow_add]; exact h2
  have hR := roundM_RNE (q / 2 ^ t) t q st tie htie
  have hsr1 : q >>> (t + 1) = q / 2 ^ t / 2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hsr0 : q >>> (t + 1 - 1) = q / 2 ^ t := by
    rw [Nat.add_sub_cancel, Nat.shiftRight_eq_div_pow]
  have hmask : q &&& (1 <<< (t + 1 - 1) - 1) = q % 2 ^ t := by
    rw [Nat.add_sub_cancel, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hq0 : (q == 0) = false := by
    have := Nat.two_pow_pos (53 + t); simp; omega
  have ht : decide (E + Int.ofNat (53 + t + 1) - Int.ofNat (52 + 1) < -1074) = false := by
    simp only [Int.ofNat_eq_natCast, decide_eq_false_iff_not]; omega
  have hs : E - (E + Int.ofNat (53 + t + 1) - Int.ofNat (52 + 1)) = -((t + 1 : Nat) : Int) := by
    simp only [Int.ofNat_eq_natCast]; omega
  have hs2 : ¬ (-((t + 1 : Nat) : Int) ≥ 0) := by omega
  unfold roundDyadic
  simp only [fb64, minExp2_64, maxExp2_64, hq0, hlog,
    Bool.false_and, Bool.not_false, Bool.false_eq_true, ite_false, ht, hs, hs2]
  simp only [Int.neg_neg, Int.toNat_natCast, rshiftWithRoundSticky,
    show ¬ (t + 1 > 53 + t + 1 + 1) by omega, ite_false, hsr1, hsr0, hmask, hR]
  have hRb := roundM_bounds tie hM1 hM2
  generalize roundM (q / 2 ^ t) tie = R at *
  simp only [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Int.ofNat_eq_natCast, Nat.pow_one]
  unfold b64pack
  clear ht hs hs2 hR
  have hb : ¬ (E + ((53 + t + 1 : Nat) : Int) - ((52 + 1 : Nat) : Int) > (971 : Int)) := by omega
  by_cases hc : 2 ^ (52 + 1) ≤ R
  · have hR53 : R = 2 ^ 53 := by omega
    subst hR53
    simp only [hc, ite_true]
    have ha : (E + ↑t + 1 + 1074).toNat * 2 ^ 52 + 2 ^ 53 < 2047 * 2 ^ 52 := by omega
    have hb' : ¬ (E + ((53 + t + 1 : Nat) : Int) - ((52 + 1 : Nat) : Int) + 1 > (971 : Int)) := by omega
    have hc' : ¬ (2 ^ 53 / 2 < 2 ^ 52) := by omega
    rw [if_pos ha, if_neg hb', if_neg hc', packNat64 (by omega) (by omega)]
    refine congrArg some ?_
    dsimp only
    omega
  · simp only [hc, ite_false]
    have ha : (E + ↑t + 1 + 1074).toNat * 2 ^ 52 + R < 2047 * 2 ^ 52 := by omega
    have hc' : ¬ (R < 2 ^ 52) := by omega
    rw [if_pos ha, if_neg hb, if_neg hc', packNat64 (by omega) (by omega)]
    refine congrArg some ?_
    dsimp only
    omega

end SimdJson.Proofs.Clinger
