import SimdJson.Proofs.NumFrac.Skip

/-!
# Number mantissa, short fraction path: the conversion

`dup v6, (t - 16); dup v7, il; add v4, v18, v6; cmge v0, v4, v7; sub v4, v4, v0;
tbl v4, {v2}, v4`, the reduction and `umaddl`: the `t = il + fl` digits around the point.
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib SimdJson.Spec SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes)
open SimdJson.Proofs.NeonSteps (lane8 lane64 tbl16 add16)

/-- **The short fraction conversion.** -/
theorem nf_short_conv (rd : Nat → UInt8) (D il t : Nat) (hil1 : 1 ≤ il) (hilt : il < t)
    (ht : t ≤ 15) (hdig : ∀ j, j < t → isDigit (skipRd rd D il j) = true) (X Y : BitVec 64)
    (hX : X.truncate 8 = BitVec.ofNat 8 (t + 240)) (hY : Y.truncate 8 = BitVec.ofNat 8 il) :
    (lane64 (kRed (tbl16 (BitVec.ofNat 128 (digitLanes rd D))
        (sub16 (add16 C18 (dup16 X)) (cmge16 (add16 C18 (dup16 X)) (dup16 Y))))) 0).toNat
        % 2 ^ 32 * 10 ^ 8 +
      (lane64 (kRed (tbl16 (BitVec.ofNat 128 (digitLanes rd D))
        (sub16 (add16 C18 (dup16 X)) (cmge16 (add16 C18 (dup16 X)) (dup16 Y))))) 0).toNat
        / 2 ^ 32 = decVal (skipRd rd D il) 0 t := by
  generalize hT : tbl16 (BitVec.ofNat 128 (digitLanes rd D))
    (sub16 (add16 C18 (dup16 X)) (cmge16 (add16 C18 (dup16 X)) (dup16 Y))) = T
  have hlane : ∀ i, i < 16 →
      n8 T i = if 16 - t ≤ i then digitVal (skipRd rd D il (0 + (i + t - 16))) else 0 := by
    intro i hi
    rw [← lane8_toNat T ⟨i, hi⟩, ← hT, SimdJson.Proofs.NeonSteps.lane8_tbl16, lane8_sub16,
      lane8_cmge16, SimdJson.Proofs.NeonSteps.lane8_add16, lane8_dup16, lane8_dup16, hX, hY]
    have hc : lane8 C18 ⟨i, hi⟩ = BitVec.ofNat 8 i := by
      have : ∀ j : Fin 16, lane8 C18 j = BitVec.ofNat 8 j.val := by decide
      exact this ⟨i, hi⟩
    rw [hc]
    generalize hx : BitVec.ofNat 8 i + BitVec.ofNat 8 (t + 240) = x
    have hxn : x.toNat = (i + t + 240) % 256 := by
      rw [← hx]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hyn : (BitVec.ofNat 8 il).toNat = il := by simp; omega
    have hidx := skip8_toNat x (BitVec.ofNat 8 il) (by omega)
    rw [hxn, hyn] at hidx
    by_cases hlt : 16 - t ≤ i
    · rw [if_pos hlt]
      have hm : (i + t + 240) % 256 = i + t - 16 := by omega
      rw [hm] at hidx
      have h16 : (x - if (BitVec.ofNat 8 il).sle x then 0xff#8 else 0#8).toNat < 16 := by
        rw [hidx]; split <;> omega
      rw [dif_pos h16, lane8_toNat, n8_ofNat_digitLanes _ _ _ h16]
      have hd := digit_lane _ (hdig (i + t - 16) (by omega))
      rw [Nat.zero_add, ← hd.1]
      unfold skipRd
      rw [hidx]
      congr 3
      by_cases hle : il ≤ i + t - 16
      · rw [if_pos ⟨by omega, hle⟩, if_neg (by omega)]
      · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg hlt]
      have h16 : ¬ (x - if (BitVec.ofNat 8 il).sle x then 0xff#8 else 0#8).toNat < 16 := by
        rw [hidx]; split <;> omega
      rw [dif_neg h16]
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
  exact dec16_shift (skipRd rd D il) 0 t (by omega) (n8 T) hlane

end SimdJson.Stage2.NumFrac
