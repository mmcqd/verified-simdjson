import SimdJson.Model.Stage2Number
import ProofLib.Lemmas

/-!
# Number tails: the arithmetic of `EISEL_LEMIRE_Q48`

Bit-vector facts about the registers the inline Eisel–Lemire block computes, and their `Nat`
readings, stated over generalised bit vectors (no `2^64`-size literal is ever evaluated).
-/

namespace SimdJson.Stage2

open SimdJson.Model.Stage2 (elInline clz64)
open SimdJson.Format.Stage2Tables (fastPow5 powerOfFive128 bitLength)

/-! ## The table entries -/

theorem powerOfFive128_lt (q : Int) (h1 : -48 ≤ q) (h2 : q ≤ 47) :
    powerOfFive128 q < 2 ^ 128 := by
  unfold powerOfFive128 bitLength
  split
  · -- `q ≥ 0`
    simp only
    have hp := @Nat.lt_log2_self (5 ^ q.toNat)
    have hle : 5 ^ q.toNat ≤ 5 ^ 47 := Nat.pow_le_pow_right (by omega) (by omega)
    have h47 : (5 : Nat) ^ 47 < 2 ^ 110 := by decide
    have hL : (5 ^ q.toNat).log2 < 110 := (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide)))).2 (by omega)
    rw [if_pos (by omega)]
    generalize hL' : (5 ^ q.toNat).log2 = L at hp hL
    generalize 5 ^ q.toNat = p at hp hle
    have h3 : p * 2 ^ (128 - (L + 1)) < 2 ^ (L + 1) * 2 ^ (128 - (L + 1)) :=
      Nat.mul_lt_mul_of_pos_right hp (Nat.two_pow_pos _)
    rw [← Nat.pow_add, show L + 1 + (128 - (L + 1)) = 128 by omega] at h3
    exact h3
  · -- `q < 0`
    simp only
    have hn1 : 1 ≤ (-q).toNat := by omega
    have hle : 5 ^ (-q).toNat ≤ 5 ^ 48 := Nat.pow_le_pow_right (by omega) (by omega)
    have h48 : (5 : Nat) ^ 48 < 2 ^ 112 := by decide
    have h5 : 5 ≤ 5 ^ (-q).toNat := by
      calc 5 = 5 ^ 1 := by rfl
        _ ≤ 5 ^ (-q).toNat := Nat.pow_le_pow_right (by omega) hn1
    have hodd : 5 ^ (-q).toNat % 2 = 1 := by
      rw [Nat.pow_mod]; simp
    have hp := @Nat.lt_log2_self (5 ^ (-q).toNat)
    have hge := @Nat.log2_self_le (5 ^ (-q).toNat) (by omega)
    have hL1 : 1 ≤ (5 ^ (-q).toNat).log2 := by
      rcases Nat.eq_zero_or_pos (5 ^ (-q).toNat).log2 with h | h
      · rw [h] at hp; omega
      · exact h
    generalize (5 ^ (-q).toNat).log2 = L at hp hge hL1
    generalize 5 ^ (-q).toNat = p at hp hge hodd h5 hle
    have hne : 2 ^ L ≠ p := by
      intro h
      have : 2 ^ L % 2 = 0 := by
        obtain ⟨j, rfl⟩ : ∃ j, L = j + 1 := ⟨L - 1, by omega⟩
        rw [Nat.pow_succ]; simp
      omega
    have hA : 2 ^ L + 1 ≤ p := by omega
    have hpos : 0 < p := by omega
    rw [show L + 1 + 127 = L + 128 by omega, Nat.pow_add]
    have hd : 2 ^ L * 2 ^ 128 / p < 2 ^ 128 - 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      have hm := Nat.mul_le_mul_left (2 ^ 128) hA
      rw [Nat.mul_add, Nat.mul_one] at hm
      rw [Nat.sub_mul]
      have h2p : 2 * p < 2 ^ 128 := by omega
      generalize (2 : Nat) ^ 128 = W at hm h2p ⊢
      rw [Nat.mul_comm (2 ^ L) W]
      omega
    omega

theorem fastPow5_fst_lt (q : Int) (h1 : -48 ≤ q) (h2 : q ≤ 47) : (fastPow5 q).1 < 2 ^ 64 := by
  unfold fastPow5
  simp only
  have h := powerOfFive128_lt q h1 h2
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  exact h

theorem fastPow5_snd_bounds (q : Int) (h1 : -48 ≤ q) (h2 : q ≤ 47) :
    900 ≤ (fastPow5 q).2 ∧ (fastPow5 q).2 < 1300 := by
  unfold fastPow5
  simp only
  rw [Int.fdiv_eq_ediv, if_pos (Or.inl (by omega))]
  omega

/-! ## Register readings -/

/-- `add x10, x13, #48; cmp x10, #95; b.hi`: taken iff `q ∉ [-48, 47]`. -/
theorem el_range_iff (e : Int) (h1 : -2 ^ 63 ≤ e) (h2 : e < 2 ^ 63) :
    (95#64).ult (BitVec.ofInt 64 e + 48#64) = true ↔ (e < -48 ∨ 47 < e) := by
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofInt,
    BitVec.toNat_ofNat]
  omega

/-- `clz x10, x14; lsl x10, x14, x10` on `0 < sig < 2^64`. -/
theorem el_norm (sig : Nat) (h0 : 0 < sig) (h1 : sig < 2 ^ 64) :
    (BitVec.ofNat 64 sig).clz.toNat = clz64 sig ∧
    ((BitVec.ofNat 64 sig) <<< ((BitVec.ofNat 64 sig).clz.toNat % 64)).toNat =
      sig * 2 ^ clz64 sig ∧
    sig * 2 ^ clz64 sig < 2 ^ 64 ∧ clz64 sig ≤ 63 := by
  have hs : (BitVec.ofNat 64 sig).toNat = sig := by simp; omega
  have hc := ProofLib.clz_eq_log2_64 (BitVec.ofNat 64 sig) (by omega)
  rw [hs] at hc
  have hl : sig.log2 < 64 := (Nat.log2_lt (by omega)).2 h1
  have hlt := @Nat.lt_log2_self sig
  have hct : (BitVec.ofNat 64 sig).clz.toNat = clz64 sig := by
    rw [hc]; simp [clz64]; omega
  have hb : sig * 2 ^ clz64 sig < 2 ^ 64 := by
    have h3 : sig * 2 ^ clz64 sig < 2 ^ (sig.log2 + 1) * 2 ^ clz64 sig :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos _)
    rw [← Nat.pow_add, show sig.log2 + 1 + clz64 sig = 64 by simp [clz64]; omega] at h3
    exact h3
  refine ⟨hct, ?_, hb, by simp only [clz64]; omega⟩
  have h64 : clz64 sig % 64 = clz64 sig := Nat.mod_eq_of_lt (by simp only [clz64]; omega)
  rw [hct, BitVec.toNat_shiftLeft, hs, Nat.shiftLeft_eq, h64]
  exact Nat.mod_eq_of_lt hb

/-- `mul` and `umulh`. -/
theorem el_mul (I T : BitVec 64) :
    (I * T).toNat = I.toNat * T.toNat % 2 ^ 64 ∧
    (BitVec.truncate 64 ((BitVec.zeroExtend 128 I * BitVec.zeroExtend 128 T) >>> 64)).toNat =
      I.toNat * T.toNat / 2 ^ 64 := by
  refine ⟨BitVec.toNat_mul _ _, ?_⟩
  have hp : I.toNat * T.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' I.isLt T.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  have hI := I.isLt
  have hT := T.isLt
  rw [Nat.mod_eq_of_lt (a := I.toNat) (b := 2 ^ 128) (by omega),
    Nat.mod_eq_of_lt (a := T.toNat) (b := 2 ^ 128) (by omega),
    Nat.mod_eq_of_lt (a := I.toNat * T.toNat) (b := 2 ^ 128) (by omega)]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  omega

/-- `and x10, x15, #0x1ff; cmp x10, #0x1ff; b.eq`. -/
theorem el_c1_iff (H : BitVec 64) : (H &&& 511#64 == 511#64) = true ↔ H.toNat % 512 = 511 := by
  have h : (H &&& 511#64).toNat = H.toNat % 512 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 9
  rw [beq_iff_eq]
  constructor
  · intro he; rw [he] at h; simp at h; omega
  · intro he; apply BitVec.eq_of_toNat_eq; rw [h, he]; simp

/-- `lsr x10, x15, #63; lsr x15, x15, x10`. -/
theorem el_upper (H : BitVec 64) :
    (H >>> 63).toNat = H.toNat / 2 ^ 63 ∧ H.toNat / 2 ^ 63 ≤ 1 ∧
    (H >>> ((H >>> 63).toNat % 64)).toNat = H.toNat / 2 ^ (H.toNat / 2 ^ 63) := by
  have hH := H.isLt
  have h1 : (H >>> 63).toNat = H.toNat / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨h1, by omega, ?_⟩
  rw [h1, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `cmp x12, #1; and x12, x15, #0x3ff; eor x12, x12, #0x200; ccmp x12, #0, #0, ls; b.eq`. -/
theorem el_c2_iff (L H2 : BitVec 64) :
    (if L.ule 1#64 = true then H2 &&& 1023#64 ^^^ 512#64 == 0#64 else false) = true ↔
      (L.toNat ≤ 1 ∧ H2.toNat % 1024 = 512) := by
  have h : (H2 &&& 1023#64).toNat = H2.toNat % 1024 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 10
  have hx : (H2 &&& 1023#64 ^^^ 512#64 == 0#64) = (H2 &&& 1023#64 == 512#64) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; bv_decide
  rw [hx]
  by_cases hl : L.ule 1#64 = true
  · rw [if_pos hl, beq_iff_eq]
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hl
    constructor
    · intro he; rw [he] at h; simp at h; exact ⟨by omega, by omega⟩
    · intro he; apply BitVec.eq_of_toNat_eq; rw [h, he.2]; simp
  · rw [if_neg hl]
    simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat] at hl
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h'; omega

/-- The packing `add x14, x15, #0x200; lsr x14, x14, #10; add x12, x12, x10;
    add x12, x12, x14, lsr #53; bfi x14, x12, #52, #11; orr x14, x14, x11, lsl #63`, as a
    bit-vector identity. -/
theorem el_pack_bv (H2 X N : BitVec 64) (hH2 : H2 >>> 63 = 0#64) (hN : N >>> 1 = 0#64) :
    ((H2 + 512#64) >>> 10 &&& 9227875636482146303#64 ||| (X &&& 2047#64) <<< 52 ||| N <<< 63) =
      ((H2 + 512#64) >>> 10 &&& 4503599627370495#64) + (X &&& 2047#64) <<< 52 + N <<< 63 := by
  bv_decide

/-- The packed result, read as a number: mantissa `m % 2^52`, exponent field, sign. -/
theorem el_pack (H H2 B LZ : BitVec 64) (neg : Bool) (hH2 : H2.toNat < 2 ^ 63)
    (hle : LZ.toNat ≤ B.toNat) (hB : B.toNat < 2 ^ 62) :
    ((H2 + 512#64) >>> 10 &&& 9227875636482146303#64 |||
        (B - LZ + (H >>> 63 + (H2 + 512#64) >>> 63) &&& 2047#64) <<< 52 |||
        (if neg = true then 1#64 else 0#64) <<< 63) =
      BitVec.ofNat 64 (SimdJson.Model.Stage2.signBit neg + ((H2.toNat + 512) / 1024 % 2 ^ 52 +
        (B.toNat - LZ.toNat + H.toNat / 2 ^ 63 + (H2.toNat + 512) / 1024 / 2 ^ 53) % 2048 * 2 ^ 52)) := by
  have hH2' : H2 >>> 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; simp; omega
  have hN : (if neg = true then 1#64 else 0#64) >>> 1 = 0#64 := by cases neg <;> decide
  rw [el_pack_bv _ _ _ hH2' hN]
  apply BitVec.eq_of_toNat_eq
  have hHl := H.isLt
  have hs : (H2 + 512#64).toNat = H2.toNat + 512 := by
    rw [BitVec.toNat_add]; simp; omega
  have ha : ((H2 + 512#64) >>> 10 &&& 4503599627370495#64).toNat = (H2.toNat + 512) / 1024 % 2 ^ 52 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hs, Nat.shiftRight_eq_div_pow]
    have h52 : (4503599627370495#64).toNat = 2 ^ 52 - 1 := by decide
    rw [h52, Nat.and_two_pow_sub_one_eq_mod]
  generalize hX : B - LZ + (H >>> 63 + (H2 + 512#64) >>> 63) = X
  have hX' : X.toNat % 2048 =
      (B.toNat - LZ.toNat + H.toNat / 2 ^ 63 + (H2.toNat + 512) / 1024 / 2 ^ 53) % 2048 := by
    rw [← hX, Nat.div_div_eq_div_mul]
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hs]
    have hLZ := LZ.isLt
    omega
  have hb : ((X &&& 2047#64) <<< 52).toNat = X.toNat % 2048 * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq]
    have h11 : (2047#64).toNat = 2 ^ 11 - 1 := by decide
    rw [h11, Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.mod_eq_of_lt
    omega
  have hc : ((if neg = true then 1#64 else 0#64) <<< 63).toNat = SimdJson.Model.Stage2.signBit neg := by
    cases neg <;> decide
  have hsb : SimdJson.Model.Stage2.signBit neg ≤ 2 ^ 63 := by
    cases neg <;> simp [SimdJson.Model.Stage2.signBit]
  have hsb2 : SimdJson.Model.Stage2.signBit neg = 0 ∨ SimdJson.Model.Stage2.signBit neg = 2 ^ 63 := by
    cases neg <;> simp [SimdJson.Model.Stage2.signBit]
  rw [BitVec.toNat_add, BitVec.toNat_add, ha, hb, hc, hX', BitVec.toNat_ofNat]
  omega

/-- **The registers of `EISEL_LEMIRE_Q48` against `elInline`**, for `0 < sig < 2^64` and
    `-48 ≤ e ≤ 47`: each of the two deferral branches is taken exactly when `elInline` defers,
    and otherwise the packed `x14` is the sign plus `elInline`'s bits. -/
theorem el_inline_regs (sig : Nat) (e : Int) (h0 : 0 < sig) (h1 : sig < 2 ^ 64)
    (he1 : -48 ≤ e) (he2 : e ≤ 47)
    (X T B I H L H2 : BitVec 64)
    (hX : BitVec.ofNat 64 sig = X) (hT : BitVec.ofNat 64 (fastPow5 e).1 = T)
    (hB : BitVec.ofNat 64 (fastPow5 e).2 = B)
    (hI : X <<< (X.clz.toNat % 64) = I)
    (hH : BitVec.truncate 64 ((BitVec.zeroExtend 128 I * BitVec.zeroExtend 128 T) >>> 64) = H)
    (hL : I * T = L) (hH2 : H >>> ((H >>> 63).toNat % 64) = H2) :
    ((H &&& 511#64 == 511#64) = true → elInline sig e = none) ∧
    (¬ (H &&& 511#64 == 511#64) = true →
      (if L.ule 1#64 = true then H2 &&& 1023#64 ^^^ 512#64 == 0#64 else false) = true →
      elInline sig e = none) ∧
    (¬ (H &&& 511#64 == 511#64) = true →
      ¬ (if L.ule 1#64 = true then H2 &&& 1023#64 ^^^ 512#64 == 0#64 else false) = true →
      ∃ bits, elInline sig e = some bits ∧ ∀ neg : Bool,
        ((H2 + 512#64) >>> 10 &&& 9227875636482146303#64 |||
          (B - X.clz + (H >>> 63 + (H2 + 512#64) >>> 63) &&& 2047#64) <<< 52 |||
          (if neg = true then 1#64 else 0#64) <<< 63) =
        BitVec.ofNat 64 (SimdJson.Model.Stage2.signBit neg + bits)) := by
  obtain ⟨hclz, hIv, hIb, hlz63⟩ := el_norm sig h0 h1
  rw [hX] at hclz hIv
  rw [hI] at hIv
  have ht := fastPow5_fst_lt e he1 he2
  have hbe := fastPow5_snd_bounds e he1 he2
  have hTn : T.toNat = (fastPow5 e).1 := by rw [← hT]; simp; omega
  have hBn : B.toNat = (fastPow5 e).2 := by rw [← hB]; simp; omega
  obtain ⟨hLn, hHn⟩ := el_mul I T
  rw [hL, hIv, hTn] at hLn
  rw [hH, hIv, hTn] at hHn
  obtain ⟨_, hU1, hH2n⟩ := el_upper H
  rw [hH2] at hH2n
  have hc1 := el_c1_iff H
  have hc2 := el_c2_iff L H2
  unfold elInline
  rw [if_neg (by omega)]
  dsimp only
  rw [← hLn, ← hHn, ← hH2n]
  refine ⟨fun h => by rw [if_pos (hc1.1 h)], fun h h' => ?_, fun h h' => ?_⟩
  · rw [if_neg (fun h'' => h (hc1.2 h'')), if_pos (hc2.1 h')]
  · rw [if_neg (fun h'' => h (hc1.2 h'')), if_neg (fun h'' => h' (hc2.2 h''))]
    refine ⟨_, rfl, fun neg => ?_⟩
    have hH2b : H2.toNat < 2 ^ 63 := by
      have := H.isLt
      rcases (show H.toNat / 2 ^ 63 = 0 ∨ H.toNat / 2 ^ 63 = 1 by omega) with hu | hu <;>
        rw [hu] at hH2n <;> simp at hH2n <;> omega
    rw [el_pack H H2 B X.clz neg hH2b (by rw [hclz, hBn]; omega) (by rw [hBn]; omega), hBn, hclz]

end SimdJson.Stage2
