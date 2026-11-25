import SimdJson.Proofs.NumRoutines.ElExec2
import SimdJson.Proofs.Float.Tables

/-!
# `.Leisel_lemire_fast`: the registers compute `elGeneral`

The bit-vector descriptions `elProd2`, `elTie`, `elRound` (one per stretch of code, see
`ElExec.lean` / `ElExec2.lean`) agree with the `Nat` / `Int` arithmetic of `elGeneral`.
-/

namespace SimdJson.Stage2

open SimdJson.Model.Stage2 (clz64 elGeneral ElResult)
open SimdJson.Format.Stage2Tables (powerOfFive128)

/-! ## Small conversions -/

theorem toInt_ofInt_small (x : Int) (h1 : -2 ^ 63 ≤ x) (h2 : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; exact Int.bmod_eq_of_le (by omega) (by omega)

theorem ofNat_ne_zero (sig : Nat) (h0 : 0 < sig) (h : sig < 2 ^ 64) : BitVec.ofNat 64 sig ≠ 0#64 := by
  intro hz
  have := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  simp at this; omega

/-- `clz` of a non-zero 64-bit value is `clz64`. -/
theorem clz_ofNat (sig : Nat) (h0 : 0 < sig) (h : sig < 2 ^ 64) :
    (BitVec.ofNat 64 sig).clz.toNat = clz64 sig := by
  have hx := ofNat_ne_zero sig h0 h
  have hle0 := BitVec.clz_le (x := BitVec.ofNat 64 sig)
  have hle : (BitVec.ofNat 64 sig).clz.toNat ≤ 64 :=
    Nat.le_trans (BitVec.le_def.mp hle0) (by simp)
  have hlo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by omega) hx
  have hhi := BitVec.toNat_lt_two_pow_sub_clz (x := BitVec.ofNat 64 sig)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at hlo hhi
  generalize (BitVec.ofNat 64 sig).clz.toNat = c at *
  have hc : c ≠ 64 := by
    intro hc; subst hc; simp at hhi; omega
  have hlog : Nat.log2 sig = 63 - c := by
    rw [Nat.log2_eq_iff (by omega)]
    refine ⟨by simpa using hlo, ?_⟩
    rw [show 63 - c + 1 = 64 - c by omega]; exact hhi
  unfold clz64; omega

theorem clz64_le (sig : Nat) : clz64 sig ≤ 63 := by unfold clz64; omega

/-- `lsl x14, x14, clz`: the normalized significand. -/
theorem norm_toNat (sig : Nat) (h0 : 0 < sig) (h : sig < 2 ^ 64) :
    (normBV (BitVec.ofNat 64 sig)).toNat = sig * 2 ^ clz64 sig ∧
      2 ^ 63 ≤ sig * 2 ^ clz64 sig ∧ sig * 2 ^ clz64 sig < 2 ^ 64 := by
  have hc := clz_ofNat sig h0 h
  have hx := ofNat_ne_zero sig h0 h
  have hlo := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by omega) hx
  have hhi := BitVec.toNat_lt_two_pow_sub_clz (x := BitVec.ofNat 64 sig)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, hc] at hlo hhi
  have hl := clz64_le sig
  generalize clz64 sig = c at *
  have hp1 : sig * 2 ^ c < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos c)
    rwa [← Nat.pow_add, show 64 - c + c = 64 by omega] at this
  have hp2 : 2 ^ 63 ≤ sig * 2 ^ c := by
    have := Nat.mul_le_mul_right (2 ^ c) hlo
    rwa [← Nat.pow_add, show 64 - 1 - c + c = 63 by omega] at this
  refine ⟨?_, hp2, hp1⟩
  unfold normBV
  rw [BitVec.toNat_shiftLeft, hc, Nat.mod_eq_of_lt (by omega : c < 64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hp1]

/-- `mul` / `asr #16` of `q * 217706` over the table's range, by computation. -/
theorem e0_table : ∀ n : Nat, n < 651 →
    ((BitVec.ofInt 64 ((n : Int) - 342)) * 217706#64).sshiftRight 16 =
      BitVec.ofInt 64 (Int.fdiv (((n : Int) - 342) * 217706) 65536) := by
  decide +kernel

theorem e0_shift (q : Int) (h1 : -342 ≤ q) (h2 : q ≤ 308) :
    ((BitVec.ofInt 64 q) * 217706#64).sshiftRight 16 = BitVec.ofInt 64 (Int.fdiv (q * 217706) 65536) := by
  have := e0_table (q + 342).toNat (by omega)
  rwa [show (((q + 342).toNat : Nat) : Int) - 342 = q by omega] at this

theorem fdiv_bounds (q : Int) (h1 : -342 ≤ q) (h2 : q ≤ 308) :
    -1137 ≤ Int.fdiv (q * 217706) 65536 ∧ Int.fdiv (q * 217706) 65536 ≤ 1023 := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; omega

/-- The biased binary exponent before normalization, `x12` after `sub x12, x12, x11`. -/
theorem e0_toInt (sig : Nat) (q : Int) (h0 : 0 < sig) (h : sig < 2 ^ 64) (h1 : -342 ≤ q)
    (h2 : q ≤ 308) :
    ((BitVec.ofInt 64 q * 217706#64).sshiftRight 16 + 1087#64 - (BitVec.ofNat 64 sig).clz).toInt =
      Int.fdiv (q * 217706) 65536 + 1087 - clz64 sig := by
  rw [e0_shift q h1 h2]
  have hb := fdiv_bounds q h1 h2
  have hc := clz_ofNat sig h0 h
  have hl := clz64_le sig
  generalize Int.fdiv (q * 217706) 65536 = F at *
  have hcl : (BitVec.ofNat 64 sig).clz = BitVec.ofNat 64 (clz64 sig) := by
    apply BitVec.eq_of_toNat_eq; rw [hc]; simp; omega
  rw [hcl]
  generalize clz64 sig = c at *
  have : BitVec.ofInt 64 F + 1087#64 - BitVec.ofNat 64 c = BitVec.ofInt 64 (F + 1087 - c) := by
    apply BitVec.eq_of_toInt_eq
    rw [toInt_ofInt_small _ (by omega) (by omega)]
    simp only [BitVec.toInt_sub, BitVec.toInt_add, BitVec.toInt_ofInt]
    have a2 : (1087#64).toInt = 1087 := rfl
    have a3 : (BitVec.ofNat 64 c).toInt = c := by
      rw [BitVec.toInt_eq_toNat_of_lt (by simp; omega)]; simp; omega
    rw [a2, a3, Int.bmod_eq_of_le (n := F) (by omega) (by omega),
      Int.bmod_eq_of_le (n := F + 1087) (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
  rw [this, toInt_ofInt_small _ (by omega) (by omega)]

/-! ## The products -/

theorem umulh_toNat (a b : BitVec 64) : (umulh64 a b).toNat = a.toNat * b.toNat / 2 ^ 64 := by
  have ha := a.isLt; have hb := b.isLt
  have hab : a.toNat * b.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by omega)
    simpa [← Nat.pow_add] using this
  unfold umulh64
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := a.toNat) (by omega), Nat.mod_eq_of_lt (a := b.toNat) (by omega),
    Nat.mod_eq_of_lt hab]
  apply Nat.mod_eq_of_lt
  exact Nat.div_lt_of_lt_mul (by simpa [← Nat.pow_add] using hab)

theorem umulh_le (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a * b / 2 ^ 64 ≤ 2 ^ 64 - 2 := by
  generalize hM : 2 ^ 64 = M at *
  have hM2 : 2 ≤ M := by omega
  have h1 : a * b ≤ (M - 1) * (M - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : (M - 1) * (M - 1) < (M - 1) * M := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h3 : a * b / M < M - 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M]; omega)
  omega

theorem and511_beq (x : BitVec 64) : (x &&& 511#64 == 511#64) = decide (x.toNat % 512 = 511) := by
  have : (x &&& 511#64).toNat = x.toNat % 512 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 9
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← this]
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl

theorem carry_ult (a b : BitVec 64) : (a + b).ult a = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [BitVec.ult, decide_eq_true_iff]; bv_omega

theorem cmn2_ult (L : BitVec 64) : (L + 2#64).ult L = decide (2 ^ 64 - 2 ≤ L.toNat) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp only [BitVec.ult, decide_eq_true_iff]; bv_omega

/-- `elProd2` is the product logic of `elGeneral` (`refine`, `lo`, `hi`, and the fallback). -/
theorem elProd2_eq (i thi tlo : BitVec 64) :
    let lo1 := i.toNat * thi.toNat % 2 ^ 64
    let hi1 := i.toNat * thi.toNat / 2 ^ 64
    let second := i.toNat * tlo.toNat / 2 ^ 64
    let refine := hi1 % 512 = 511
    let lo := if refine then (lo1 + second) % 2 ^ 64 else lo1
    let hi := if refine then hi1 + (lo1 + second) / 2 ^ 64 else hi1
    elProd2 i (i * thi) (umulh64 i thi) tlo =
      if refine ∧ hi % 512 = 511 ∧ 2 ^ 64 - 2 ≤ lo then none
      else some (BitVec.ofNat 64 hi, BitVec.ofNat 64 lo) := by
  intro lo1 hi1 second refine lo hi
  have hmul : (i * thi).toNat = lo1 := by simp [lo1, BitVec.toNat_mul]
  have hh : (umulh64 i thi).toNat = hi1 := umulh_toNat i thi
  have hs : (umulh64 i tlo).toNat = second := umulh_toNat i tlo
  have hle : hi1 ≤ 2 ^ 64 - 2 := umulh_le _ _ i.isLt thi.isLt
  have hlo1 : lo1 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hsec : second < 2 ^ 64 := by rw [← hs]; exact (umulh64 i tlo).isLt
  unfold elProd2
  rw [and511_beq, hh]
  by_cases hr : hi1 % 512 = 511
  · have hlo : lo = (lo1 + second) % 2 ^ 64 := if_pos hr
    have hhi : hi = hi1 + (lo1 + second) / 2 ^ 64 := if_pos hr
    simp only [hr, decide_true, if_true, true_and]
    have hL : (i * thi + umulh64 i tlo).toNat = lo := by
      rw [BitVec.toNat_add, hmul, hs, hlo]
    have hH : (umulh64 i thi + if (i * thi + umulh64 i tlo).ult (i * thi) = true then 1#64 else 0#64).toNat
        = hi := by
      rw [carry_ult, hmul, hs, hhi]
      by_cases hc : 2 ^ 64 ≤ lo1 + second
      · rw [if_pos (by simpa using hc)]
        rw [BitVec.toNat_add, hh, show (1#64).toNat = 1 from rfl,
          show (lo1 + second) / 2 ^ 64 = 1 by omega]
        omega
      · rw [if_neg (by simpa using hc)]
        rw [BitVec.toNat_add, hh, show (0#64).toNat = 0 from rfl,
          show (lo1 + second) / 2 ^ 64 = 0 by omega]
        omega
    rw [and511_beq, cmn2_ult, hH, hL]
    by_cases hc : hi % 512 = 511 ∧ 2 ^ 64 - 2 ≤ lo
    · rw [if_pos (by simpa using hc), if_pos (show refine ∧ _ from ⟨hr, hc⟩)]
    · rw [if_neg (by simpa using hc), if_neg (show ¬ (refine ∧ _) from fun h => hc h.2)]
      congr 2
      · apply BitVec.eq_of_toNat_eq; rw [hH]; simp; omega
      · apply BitVec.eq_of_toNat_eq; rw [hL]; simp; omega
  · have hlo : lo = lo1 := if_neg hr
    have hhi : hi = hi1 := if_neg hr
    simp only [hr, decide_false, Bool.false_eq_true, if_false, false_and]
    rw [if_neg (show ¬ (refine ∧ _) from fun h => hr h.1)]
    congr 2
    · apply BitVec.eq_of_toNat_eq; rw [hh, hhi]; simp; omega
    · apply BitVec.eq_of_toNat_eq; rw [hmul, hlo]; simp; omega

/-! ## Rounding and packing -/

theorem toNat_of_toInt_nonneg (x : BitVec 64) (h : 0 ≤ x.toInt) : (x.toNat : Int) = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at *
  split <;> omega

theorem pack_eq (x y : BitVec 64) (hx : x.ult (BitVec.ofNat 64 (2 ^ 53)) = true)
    (hy : y.ule 2046#64 = true) :
    elPackBV x y = (x &&& 4503599627370495#64) + (y <<< 52) := by
  unfold elPackBV; bv_decide

theorem pack_toNat (x y : BitVec 64) (hx : x.toNat < 2 ^ 53) (hy : y.toNat ≤ 2046) :
    (elPackBV x y).toNat = x.toNat % 2 ^ 52 + y.toNat * 2 ^ 52 := by
  rw [pack_eq x y (by simp [BitVec.ult]; omega) (by simp [BitVec.ule]; omega)]
  have h1 : (x &&& 4503599627370495#64).toNat = x.toNat % 2 ^ 52 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 52
  have h2 : (y <<< 52).toNat = y.toNat * 2 ^ 52 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; omega
  rw [BitVec.toNat_add, h1, h2]; apply Nat.mod_eq_of_lt; omega

theorem round_half (m : BitVec 64) (hm : m.toNat < 2 ^ 54) :
    ((m + (m &&& 1#64)) >>> 1).toNat = (m.toNat + m.toNat % 2) / 2 := by
  have h1 : (m &&& 1#64).toNat = m.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod m.toNat 1
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, h1, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega)]

theorem slt2046 (e : BitVec 64) : (2046#64).slt e = decide (2046 < e.toInt) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt]; rfl

/-- `elRound` is the rounding and packing of `elGeneral`. -/
theorem elRound_eq (m e : BitVec 64) (hm : m.toNat < 2 ^ 54) (he1 : 1 ≤ e.toInt)
    (he2 : e.toInt ≤ 4000) :
    let M := (m.toNat + m.toNat % 2) / 2
    let E : Int := if M = 2 ^ 53 then e.toInt + 1 else e.toInt
    let M' := if M = 2 ^ 53 then 2 ^ 52 else M
    (elRound m e).map BitVec.toNat = if 2046 < E then none else some (M' % 2 ^ 52 + E.toNat * 2 ^ 52) := by
  intro M E M'
  have hM := round_half m hm
  have hMle : M ≤ 2 ^ 53 := by omega
  have hb : ((m + (m &&& 1#64)) >>> 1).getLsbD 53 = decide (M = 2 ^ 53) := by
    rw [BitVec.getLsbD, hM, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_decide]; omega
  unfold elRound
  simp only []
  rw [hb]
  by_cases hov : M = 2 ^ 53
  · have hE : E = e.toInt + 1 := if_pos hov
    have hM' : M' = 2 ^ 52 := if_pos hov
    have he1' : (e + 1#64).toInt = e.toInt + 1 := by
      rw [BitVec.toInt_add, show (1#64).toInt = 1 from rfl]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    rw [if_pos (by simpa using hov), slt2046, he1', hM', hE]
    by_cases hg : 2046 < e.toInt + 1
    · rw [if_pos (by simpa using hg), if_pos hg]; rfl
    · rw [if_neg (by simpa using hg), if_neg hg]
      simp only [Option.map_some]
      have hn := toNat_of_toInt_nonneg (e + 1#64) (by omega)
      have h52 : (4503599627370496#64 : BitVec 64).toNat = 2 ^ 52 := rfl
      rw [pack_toNat _ _ (by rw [h52]; omega) (by omega)]
      refine congrArg some ?_
      rw [h52]
      omega
  · have hE : E = e.toInt := if_neg hov
    have hM' : M' = M := if_neg hov
    rw [if_neg (by simpa using hov), slt2046, hM', hE]
    by_cases hg : 2046 < e.toInt
    · rw [if_pos (by simpa using hg), if_pos hg]; rfl
    · rw [if_neg (by simpa using hg), if_neg hg]
      simp only [Option.map_some]
      have hn := toNat_of_toInt_nonneg e (by omega)
      rw [pack_toNat _ _ (by omega) (by omega), hM]
      refine congrArg some ?_
      omega

/-! ## The tie check -/

theorem getLsbD0_eq (x : BitVec 64) : x.getLsbD 0 = decide (x.toNat % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_zero]

theorem msb63_eq (x : BitVec 64) : x.getLsbD 63 = decide (x.toInt < 0) := by
  rw [← BitVec.msb_eq_toInt, BitVec.msb_eq_getLsbD_last]

theorem slt23 (q : BitVec 64) : (23#64).slt q = decide (23 < q.toInt) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, BitVec.slt_iff_toInt_lt]; rfl

theorem beq0 (x : BitVec 64) : (x == 0#64) = decide (x.toNat = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl

theorem and3_beq (x : BitVec 64) : (x &&& 3#64 == 1#64) = decide (x.toNat % 4 = 1) := by
  have : (x &&& 3#64).toNat = x.toNat % 4 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 2
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← this]
  constructor
  · intro h; rw [h]; rfl
  · intro h; apply BitVec.eq_of_toNat_eq; rw [h]; rfl

theorem clear_bit0 (x : BitVec 64) (h : x.toNat % 2 = 1) :
    (x &&& 18446744073709551614#64).toNat = x.toNat - 1 := by
  have hb : x &&& 1#64 = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    show x.toNat &&& (2 ^ 1 - 1) = 1
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  have : x &&& 18446744073709551614#64 = x - 1#64 := by bv_decide
  rw [this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp

theorem shl_beq (m hi : BitVec 64) (k : Nat) (hk : k < 64) (hmk : m.toNat * 2 ^ k ≤ hi.toNat) :
    (m <<< k == hi) = decide (m.toNat * 2 ^ k = hi.toNat) := by
  have : (m <<< k).toNat = m.toNat * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; apply Nat.mod_eq_of_lt; have := hi.isLt; omega
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← this]
  exact ⟨fun h => by rw [h], fun h => BitVec.eq_of_toNat_eq h⟩

/-- `elTie` on the values: with `k` the shift `upper + 9` and `m54 = hi >> k`. -/
theorem elTie_eq (m54 hi lo q : BitVec 64) (k : Nat) (hk : k < 64)
    (hks : (hi >>> 63 + 9#64).toNat % 64 = k) (hmk : m54.toNat * 2 ^ k ≤ hi.toNat) :
    (elTie m54 hi lo q).map BitVec.toNat =
      if m54.toNat % 2 = 1 ∧ m54.toNat * 2 ^ k = hi.toNat then
        (if q.toInt < 0 then none
         else if 23 < q.toInt then some m54.toNat
         else if lo.toNat ≠ 0 then some m54.toNat
         else if m54.toNat % 4 = 1 then some (m54.toNat - 1) else some m54.toNat)
      else some m54.toNat := by
  unfold elTie
  rw [hks, getLsbD0_eq, shl_beq _ _ k hk hmk, msb63_eq, slt23, beq0, and3_beq]
  by_cases h1 : m54.toNat % 2 = 1
  · by_cases h2 : m54.toNat * 2 ^ k = hi.toNat
    · rw [if_pos (show m54.toNat % 2 = 1 ∧ m54.toNat * 2 ^ k = hi.toNat from ⟨h1, h2⟩)]
      simp only [h1, h2, decide_true, Bool.true_eq_false, ↓reduceIte]
      by_cases h3 : q.toInt < 0
      · simp only [h3, decide_true, ↓reduceIte, Option.map_none]
      · by_cases h4 : 23 < q.toInt
        · simp only [h3, h4, decide_true, decide_false, ↓reduceIte, Option.map_some,
            Bool.false_eq_true]
        · by_cases h5 : lo.toNat = 0
          · by_cases h6 : m54.toNat % 4 = 1
            · simp only [h3, h4, h5, h6, decide_true, decide_false, ↓reduceIte, Option.map_some,
                Bool.true_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false, clear_bit0 m54 h1]
            · simp only [h3, h4, h5, h6, decide_true, decide_false, ↓reduceIte, Option.map_some,
                Bool.true_eq_false, Bool.false_eq_true, ne_eq, not_true_eq_false]
          · simp only [h3, h4, h5, decide_true, decide_false, ↓reduceIte, Option.map_some,
              Bool.true_eq_false, Bool.false_eq_true, ne_eq, not_false_eq_true]
    · rw [if_neg (show ¬ (m54.toNat % 2 = 1 ∧ m54.toNat * 2 ^ k = hi.toNat) from fun h => h2 h.2)]
      simp only [h1, h2, decide_true, decide_false, ↓reduceIte, Option.map_some,
        Bool.true_eq_false]
  · rw [if_neg (show ¬ (m54.toNat % 2 = 1 ∧ m54.toNat * 2 ^ k = hi.toNat) from fun h => h1 h.1)]
    simp only [h1, decide_false, ↓reduceIte, Option.map_some]

end SimdJson.Stage2
