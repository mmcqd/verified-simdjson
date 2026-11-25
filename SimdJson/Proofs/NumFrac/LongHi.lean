import SimdJson.Proofs.NumFrac.LongConv

/-!
# Number mantissa, long fraction path: the top three digit slots
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib SimdJson.Spec SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes)
open SimdJson.Proofs.NeonSteps (lane8 lane64 add16)

/-- Top slot `c` (`0`, `1`, `2` from the most significant): digit number `c + e - 20`, or `0`
    if that is negative. -/
def nfHb (rd : Nat → UInt8) (D il e c : Nat) : Nat :=
  if 20 ≤ c + e then digitVal (skipRd rd D il (c + e - 20)) else 0

theorem nf_hi_lane (rd : Nat → UInt8) (D il e c : Nat) (hil : il < 16) (he2 : e ≤ 21)
    (hc : c ≤ 2) (hdig : ∀ j, j < e - 1 → isDigit (skipRd rd D il j) = true)
    (R : BitVec 5 → BitVec 128) (hR2 : R 2#5 = BitVec.ofNat 128 (digitLanes rd D))
    (hR3 : R 3#5 = BitVec.ofNat 128 (digitLanes rd (D + 16))) (x : BitVec 8)
    (hx : x.toNat = (c + e + 236) % 256) :
    (tblSel R 2#5 (x - if (BitVec.ofNat 8 il).sle x then 0xff#8 else 0#8).toNat).toNat =
        nfHb rd D il e c ∧
      tblSel R 2#5 (x - if (BitVec.ofNat 8 il).sle x then 0xff#8 else 0#8).toNat ≤ 9#8 := by
  have hyn : (BitVec.ofNat 8 il).toNat = il := by simp; omega
  unfold nfHb
  by_cases h : 20 ≤ c + e
  · rw [if_pos h]
    have hj : c + e - 20 < e - 1 := by omega
    have hd := digit_lane _ (hdig _ hj)
    have hs := nf_sel_pos rd D il R hR2 hR3 x _ (c + e - 20) (by rw [hx]; omega) (by omega) hyn
      (by omega)
    refine ⟨hs.trans hd.1, ?_⟩
    rw [BitVec.le_def, hs, hd.1]
    exact hd.2
  · rw [if_neg h, nf_sel_neg R x _ (by rw [hx]; omega) (by omega)]
    exact ⟨rfl, by decide⟩

/-- **The top digit slots of the long fraction conversion** (`tbl.8b`, `fmov x10, d5`,
    `mul x10, x10, x23`, `ubfx x10, x10, #32, #16`). -/
theorem nf_long_hi (rd : Nat → UInt8) (D il e : Nat) (hil : il < 16) (he1 : 16 ≤ e)
    (he2 : e ≤ 21) (hdig : ∀ j, j < e - 1 → isDigit (skipRd rd D il j) = true) (X Y : BitVec 64)
    (hX : X.truncate 8 = BitVec.ofNat 8 (e + 236)) (hY : Y.truncate 8 = BitVec.ofNat 8 il)
    (R : BitVec 5 → BitVec 128) (hR2 : R 2#5 = BitVec.ofNat 128 (digitLanes rd D))
    (hR3 : R 3#5 = BitVec.ofNat 128 (digitLanes rd (D + 16))) :
    ((lane64 (tblN 8 1 R 2#5 (sub8 (add8 C20 (dup16 X)) (cmge8 (add8 C20 (dup16 X)) (dup16 Y))))
        0 * 0x00000001000a0064#64) >>> 32) &&& 0xffff#64 =
      BitVec.ofNat 64 (nfHb rd D il e 2 + 10 * nfHb rd D il e 1 + 100 * nfHb rd D il e 0) := by
  have hl : ∀ i : Fin 16, i.val < 8 →
      lane8 (tblN 8 1 R 2#5 (sub8 (add8 C20 (dup16 X)) (cmge8 (add8 C20 (dup16 X)) (dup16 Y)))) i =
        tblSel R 2#5 ((lane8 C20 i + BitVec.ofNat 8 (e + 236)) -
          if (BitVec.ofNat 8 il).sle (lane8 C20 i + BitVec.ofNat 8 (e + 236)) then 0xff#8
          else 0#8).toNat := by
    intro i hi
    rw [lane8_tblN8, if_pos hi, lane8_sub8, if_pos hi, lane8_cmge8, if_pos hi, lane8_add8,
      if_pos hi, lane8_dup16, lane8_dup16, hX, hY]
  have hz : ∀ i : Fin 16, i.val < 8 → lane8 C20 i = 236#8 →
      lane8 (tblN 8 1 R 2#5 (sub8 (add8 C20 (dup16 X)) (cmge8 (add8 C20 (dup16 X)) (dup16 Y)))) i =
        0#8 := by
    intro i hi hc
    rw [hl i hi, hc]
    exact nf_sel_neg R _ _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp; omega)
  have hv : ∀ (i : Fin 16) (c : Nat), i.val < 8 → c ≤ 2 → lane8 C20 i = BitVec.ofNat 8 c →
      (lane8 (tblN 8 1 R 2#5 (sub8 (add8 C20 (dup16 X))
        (cmge8 (add8 C20 (dup16 X)) (dup16 Y)))) i).toNat = nfHb rd D il e c ∧
      lane8 (tblN 8 1 R 2#5 (sub8 (add8 C20 (dup16 X))
        (cmge8 (add8 C20 (dup16 X)) (dup16 Y)))) i ≤ 9#8 := by
    intro i c hi hc hcv
    rw [hl i hi, hcv]
    exact nf_hi_lane rd D il e c hil he2 hc hdig R hR2 hR3 _
      (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  rw [lane64_zero_eq8, hz 1 (by decide) (by decide), hz 3 (by decide) (by decide),
    hz 5 (by decide) (by decide), hz 6 (by decide) (by decide), hz 7 (by decide) (by decide)]
  obtain ⟨v0, b0⟩ := hv 0 2 (by decide) (by decide) (by decide)
  obtain ⟨v2, b2⟩ := hv 2 1 (by decide) (by decide) (by decide)
  obtain ⟨v4, b4⟩ := hv 4 0 (by decide) (by decide) (by decide)
  generalize lane8 (tblN 8 1 R 2#5 (sub8 (add8 C20 (dup16 X))
    (cmge8 (add8 C20 (dup16 X)) (dup16 Y)))) 0 = B0 at v0 b0 ⊢
  generalize lane8 (tblN 8 1 R 2#5 (sub8 (add8 C20 (dup16 X))
    (cmge8 (add8 C20 (dup16 X)) (dup16 Y)))) 2 = B2 at v2 b2 ⊢
  generalize lane8 (tblN 8 1 R 2#5 (sub8 (add8 C20 (dup16 X))
    (cmge8 (add8 C20 (dup16 X)) (dup16 Y)))) 4 = B4 at v4 b4 ⊢
  rw [nf_top_mul3 B0 B2 B4 b0 b2 b4, ← v0, ← v2, ← v4]
  have l0 : B0.toNat ≤ 9 := by rw [BitVec.le_def] at b0; simpa using b0
  have l2 : B2.toNat ≤ 9 := by rw [BitVec.le_def] at b2; simpa using b2
  have l4 : B4.toNat ≤ 9 := by rw [BitVec.le_def] at b4; simpa using b4
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
    BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat]
  omega

end SimdJson.Stage2.NumFrac
