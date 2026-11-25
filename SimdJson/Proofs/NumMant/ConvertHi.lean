import SimdJson.Proofs.NumMant.Convert

/-!
# Number mantissa: the top digits of the long integer path
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib SimdJson.Spec
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes nibbleMask)
open SimdJson.Proofs.NeonSteps (lane8 lane64 splat8 tbl16 add16)

theorem top_mul (b0 b2 : BitVec 8) (h0 : b0 ≤ 9#8) (h2 : b2 ≤ 9#8) :
    (((0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ b2 ++ 0#8 ++ b0 : BitVec 64) * 0x00000001000a0064#64) >>> 32)
      &&& 0xffff#64 = b0.zeroExtend 64 + 10#64 * b2.zeroExtend 64 := by
  bv_decide

theorem tblSel_big (R : BitVec 5 → BitVec 128) (k : Nat) (hk : 32 ≤ k) :
    tblSel R 2#5 k = 0#8 := by
  unfold tblSel; rw [dif_neg (by omega)]

theorem tblSel_digit (rd : Nat → UInt8) (d : Nat) (R : BitVec 5 → BitVec 128)
    (hR2 : R 2#5 = BitVec.ofNat 128 (digitLanes rd d))
    (hR3 : R 3#5 = BitVec.ofNat 128 (digitLanes rd (d + 16))) (k : Nat) (hk : k < 32)
    (hd : isDigit (rd (d + k)) = true) :
    (tblSel R 2#5 k).toNat = digitVal (rd (d + k)) ∧ tblSel R 2#5 k ≤ 9#8 := by
  have h := tblSel_digits rd d R hR2 hR3 k hk
  have hv := digit_lane _ hd
  refine ⟨h.trans hv.1, ?_⟩
  rw [BitVec.le_def, h, hv.1]
  exact hv.2

/-- **The top digits of the long integer path** (`v20`-indexed two-register `tbl.8b`,
    `fmov x14, d5`, `mul x14, x14, x23`, `ubfx x14, x14, #32, #16`): `decVal rd d il2`. -/
theorem long_conv_hi (rd : Nat → UInt8) (d il2 : Nat) (h2 : il2 ≤ 2)
    (hdig : ∀ j, j < il2 → isDigit (rd (d + j)) = true) (x15 : BitVec 64)
    (hx15 : x15.truncate 8 = BitVec.ofNat 8 (il2 + 253)) (R : BitVec 5 → BitVec 128)
    (hR2 : R 2#5 = BitVec.ofNat 128 (digitLanes rd d))
    (hR3 : R 3#5 = BitVec.ofNat 128 (digitLanes rd (d + 16))) :
    (((lane64 (tblN 8 1 R 2#5 (add8 C20 (dup16 x15))) 0 * 0x00000001000a0064#64) >>> 32)
      &&& 0xffff#64).toNat = decVal rd d il2 := by
  have hl : ∀ i : Fin 16, i.val < 8 → lane8 (tblN 8 1 R 2#5 (add8 C20 (dup16 x15))) i =
      tblSel R 2#5 (lane8 C20 i + BitVec.ofNat 8 (il2 + 253)).toNat := by
    intro i hi
    rw [lane8_tblN8, if_pos hi, lane8_add8, if_pos hi, lane8_dup16, hx15]
  rw [lane64_zero_eq8, hl 0 (by decide), hl 1 (by decide), hl 2 (by decide), hl 3 (by decide),
    hl 4 (by decide), hl 5 (by decide), hl 6 (by decide), hl 7 (by decide)]
  have hcases : il2 = 0 ∨ il2 = 1 ∨ il2 = 2 := by omega
  rcases hcases with h | h | h <;> subst h
  · have e0 : (lane8 C20 0 + BitVec.ofNat 8 (0 + 253)).toNat = 255 := by decide
    have e1 : (lane8 C20 1 + BitVec.ofNat 8 (0 + 253)).toNat = 233 := by decide
    have e2 : (lane8 C20 2 + BitVec.ofNat 8 (0 + 253)).toNat = 254 := by decide
    have e3 : (lane8 C20 3 + BitVec.ofNat 8 (0 + 253)).toNat = 233 := by decide
    have e4 : (lane8 C20 4 + BitVec.ofNat 8 (0 + 253)).toNat = 253 := by decide
    have e5 : (lane8 C20 5 + BitVec.ofNat 8 (0 + 253)).toNat = 233 := by decide
    have e6 : (lane8 C20 6 + BitVec.ofNat 8 (0 + 253)).toNat = 233 := by decide
    have e7 : (lane8 C20 7 + BitVec.ofNat 8 (0 + 253)).toNat = 233 := by decide
    rw [e0, e1, e2, e3, e4, e5, e6, e7, tblSel_big R 255 (by decide), tblSel_big R 233 (by decide), tblSel_big R 254 (by decide), tblSel_big R 253 (by decide)]
    simp only [decVal, List.range_zero, List.foldl_nil]
    decide
  · have e0 : (lane8 C20 0 + BitVec.ofNat 8 (1 + 253)).toNat = 0 := by decide
    have e1 : (lane8 C20 1 + BitVec.ofNat 8 (1 + 253)).toNat = 234 := by decide
    have e2 : (lane8 C20 2 + BitVec.ofNat 8 (1 + 253)).toNat = 255 := by decide
    have e3 : (lane8 C20 3 + BitVec.ofNat 8 (1 + 253)).toNat = 234 := by decide
    have e4 : (lane8 C20 4 + BitVec.ofNat 8 (1 + 253)).toNat = 254 := by decide
    have e5 : (lane8 C20 5 + BitVec.ofNat 8 (1 + 253)).toNat = 234 := by decide
    have e6 : (lane8 C20 6 + BitVec.ofNat 8 (1 + 253)).toNat = 234 := by decide
    have e7 : (lane8 C20 7 + BitVec.ofNat 8 (1 + 253)).toNat = 234 := by decide
    rw [e0, e1, e2, e3, e4, e5, e6, e7, tblSel_big R 234 (by decide), tblSel_big R 255 (by decide), tblSel_big R 254 (by decide)]
    obtain ⟨hv, hb⟩ := tblSel_digit rd d R hR2 hR3 0 (by decide) (hdig 0 (by decide))
    rw [top_mul _ _ hb (by decide)]
    simp only [decVal, List.range, List.range.loop, List.foldl, Nat.add_zero] at hv ⊢
    rw [BitVec.toNat_add, BitVec.toNat_mul]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hv]
    have := (digit_lane _ (hdig 0 (by decide))).2
    simp only [Nat.add_zero] at this
    simp; omega
  · have e0 : (lane8 C20 0 + BitVec.ofNat 8 (2 + 253)).toNat = 1 := by decide
    have e1 : (lane8 C20 1 + BitVec.ofNat 8 (2 + 253)).toNat = 235 := by decide
    have e2 : (lane8 C20 2 + BitVec.ofNat 8 (2 + 253)).toNat = 0 := by decide
    have e3 : (lane8 C20 3 + BitVec.ofNat 8 (2 + 253)).toNat = 235 := by decide
    have e4 : (lane8 C20 4 + BitVec.ofNat 8 (2 + 253)).toNat = 255 := by decide
    have e5 : (lane8 C20 5 + BitVec.ofNat 8 (2 + 253)).toNat = 235 := by decide
    have e6 : (lane8 C20 6 + BitVec.ofNat 8 (2 + 253)).toNat = 235 := by decide
    have e7 : (lane8 C20 7 + BitVec.ofNat 8 (2 + 253)).toNat = 235 := by decide
    rw [e0, e1, e2, e3, e4, e5, e6, e7, tblSel_big R 235 (by decide), tblSel_big R 255 (by decide)]
    obtain ⟨hv0, hb0⟩ := tblSel_digit rd d R hR2 hR3 0 (by decide) (hdig 0 (by decide))
    obtain ⟨hv1, hb1⟩ := tblSel_digit rd d R hR2 hR3 1 (by decide) (hdig 1 (by decide))
    rw [top_mul _ _ hb1 hb0]
    simp only [decVal, List.range, List.range.loop, List.foldl, Nat.add_zero] at hv0 hv1 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_mul]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hv0, hv1]
    have := (digit_lane _ (hdig 0 (by decide))).2
    have := (digit_lane _ (hdig 1 (by decide))).2
    simp only [Nat.add_zero] at *
    simp; omega

end SimdJson.Stage2.NumMant
