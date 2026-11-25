import SimdJson.Proofs.NumFrac.Skip

/-!
# Number mantissa, long fraction path: the conversion

With `e = 16 + il2` (the position of the byte after the last fraction digit) the code builds the
20 `tbl` indices `{3 … 18} + (e - 20)` (low vector, `v19`) and `{2, _, 1, _, 0, _, _, _} + (e - 20)`
(top digits, `v20`), adds one at or after the point (`cmge`/`sub` against `dup(il)`), and looks
them up in `{v2, v3}`: digit numbers `e - 17 + i` (`i < 16`) and `e - 18`, `e - 19`, `e - 20`, i.e.
the last 19 of the `e - 1` mantissa digits.
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib SimdJson.Spec SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes)
open SimdJson.Proofs.NeonSteps (lane8 lane64 add16)

/-- An index lane at a non-negative digit number `m`: the digit's lane. -/
theorem nf_sel_pos (rd : Nat → UInt8) (D il : Nat) (R : BitVec 5 → BitVec 128)
    (hR2 : R 2#5 = BitVec.ofNat 128 (digitLanes rd D))
    (hR3 : R 3#5 = BitVec.ofNat 128 (digitLanes rd (D + 16)))
    (x y : BitVec 8) (m : Nat) (hx : x.toNat = m) (hm : m < 31) (hy : y.toNat = il)
    (hil : il < 128) :
    (tblSel R 2#5 (x - if y.sle x then 0xff#8 else 0#8).toNat).toNat =
      ((skipRd rd D il m).toNat + 208) % 256 := by
  rw [skip8_toNat x y (by omega), hx, hy]
  unfold skipRd
  by_cases h : il ≤ m
  · rw [if_pos ⟨by omega, h⟩, tblSel_digits rd D R hR2 hR3 _ (by omega), if_neg (by omega)]
  · rw [if_neg (by omega), tblSel_digits rd D R hR2 hR3 _ (by omega), if_pos (by omega)]

/-- An index lane that is negative (as a signed byte): `0`. -/
theorem nf_sel_neg (R : BitVec 5 → BitVec 128) (x y : BitVec 8) (hx : 128 ≤ x.toNat)
    (hy : y.toNat < 128) : tblSel R 2#5 (x - if y.sle x then 0xff#8 else 0#8).toNat = 0#8 := by
  rw [skip8_toNat x y hy, if_neg (by omega)]
  exact tblSel_big R _ (by have := x.isLt; omega)

/-- **The low 16 digit slots of the long fraction conversion.** -/
theorem nf_long_lo (rd : Nat → UInt8) (D il e : Nat) (hil : il < 16) (he1 : 16 ≤ e)
    (he2 : e ≤ 21) (hdig : ∀ j, j < e - 1 → isDigit (skipRd rd D il j) = true) (X Y : BitVec 64)
    (hX : X.truncate 8 = BitVec.ofNat 8 (e + 236)) (hY : Y.truncate 8 = BitVec.ofNat 8 il)
    (R : BitVec 5 → BitVec 128) (hR2 : R 2#5 = BitVec.ofNat 128 (digitLanes rd D))
    (hR3 : R 3#5 = BitVec.ofNat 128 (digitLanes rd (D + 16))) :
    (lane64 (kRed (tblN 16 1 R 2#5 (sub16 (add16 C19 (dup16 X))
        (cmge16 (add16 C19 (dup16 X)) (dup16 Y))))) 0).toNat % 2 ^ 32 * 10 ^ 8 +
      (lane64 (kRed (tblN 16 1 R 2#5 (sub16 (add16 C19 (dup16 X))
        (cmge16 (add16 C19 (dup16 X)) (dup16 Y))))) 0).toNat / 2 ^ 32 =
        decVal (skipRd rd D il) (e - 1 - min 16 (e - 1)) (min 16 (e - 1)) := by
  generalize hT : tblN 16 1 R 2#5 (sub16 (add16 C19 (dup16 X))
    (cmge16 (add16 C19 (dup16 X)) (dup16 Y))) = T
  have hlane : ∀ i, i < 16 → n8 T i = if 16 - min 16 (e - 1) ≤ i then
      digitVal (skipRd rd D il (e - 1 - min 16 (e - 1) + (i + min 16 (e - 1) - 16))) else 0 := by
    intro i hi
    rw [← lane8_toNat T ⟨i, hi⟩, ← hT, lane8_tblN16, lane8_sub16, lane8_cmge16,
      SimdJson.Proofs.NeonSteps.lane8_add16, lane8_dup16, lane8_dup16, hX, hY]
    have hc : lane8 C19 ⟨i, hi⟩ = BitVec.ofNat 8 (i + 3) := by
      have : ∀ j : Fin 16, lane8 C19 j = BitVec.ofNat 8 (j.val + 3) := by decide
      exact this ⟨i, hi⟩
    rw [hc]
    generalize hx : BitVec.ofNat 8 (i + 3) + BitVec.ofNat 8 (e + 236) = x
    have hxn : x.toNat = (i + 3 + e + 236) % 256 := by
      rw [← hx]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hyn : (BitVec.ofNat 8 il).toNat = il := by simp; omega
    by_cases h17 : 17 ≤ i + e
    · rw [if_pos (show 16 - min 16 (e - 1) ≤ i by omega)]
      rw [nf_sel_pos rd D il R hR2 hR3 x _ (i + e - 17) (by rw [hxn]; omega) (by omega) hyn
        (by omega)]
      rw [show e - 1 - min 16 (e - 1) + (i + min 16 (e - 1) - 16) = i + e - 17 by omega]
      exact (digit_lane _ (hdig _ (by omega))).1
    · rw [if_neg (show ¬ 16 - min 16 (e - 1) ≤ i by omega), nf_sel_neg R x _ (by rw [hxn]; omega) (by omega)]
      rfl
  have hle : ∀ i, i < 16 → n8 T i ≤ 9 := by
    intro i hi
    rw [hlane i hi]
    split
    · exact (digit_lane _ (hdig _ (by omega))).2
    · omega
  obtain ⟨h0, h1⟩ := kRed_lanes T hle
  rw [lane64_zero_toNat, h0, h1]
  have hb0 := n32_lt (kRed T) 0
  rw [h0] at hb0
  rw [show (dec8 (n8 T) 0 + 2 ^ 32 * dec8 (n8 T) 8) % 2 ^ 32 = dec8 (n8 T) 0 by omega,
    show (dec8 (n8 T) 0 + 2 ^ 32 * dec8 (n8 T) 8) / 2 ^ 32 = dec8 (n8 T) 8 by omega]
  exact dec16_shift (skipRd rd D il) _ _ (by omega) (n8 T) hlane

theorem nf_top_mul3 (b0 b2 b4 : BitVec 8) (h0 : b0 ≤ 9#8) (h2 : b2 ≤ 9#8) (h4 : b4 ≤ 9#8) :
    (((0#8 ++ 0#8 ++ 0#8 ++ b4 ++ 0#8 ++ b2 ++ 0#8 ++ b0 : BitVec 64) * 0x00000001000a0064#64)
      >>> 32) &&& 0xffff#64 =
      b0.zeroExtend 64 + 10#64 * b2.zeroExtend 64 + 100#64 * b4.zeroExtend 64 := by
  bv_decide

end SimdJson.Stage2.NumFrac
