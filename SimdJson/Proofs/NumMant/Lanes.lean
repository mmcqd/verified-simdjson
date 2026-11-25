import SimdJson.Proofs.NumMant.Exec

/-!
# Number mantissa: lanes of the NEON results

What each result function of `Exec.lean` does lane by lane.
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib
open SimdJson.Proofs.NeonSteps (lane8 lane32 lane64 pack16 pack8 pack4 lane8_zipSimdLanes
  lane32_zipSimdLanes shift_mask_eq_lane8 shift_mask_eq_lane32 lane8_pack16 lane32_pack4
  lane8_pack8)

/-- Case-split a `Fin 16`. -/
local macro "fin16_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
               k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
             rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
               subst h))

local macro "fin8_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
             rcases hcases with h | h | h | h | h | h | h | h <;> subst h))

local macro "fin4_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
             rcases hcases with h | h | h | h <;> subst h))

/-- Halfword lane `j` of a 128-bit vector (`v.h[j]`). -/
def lane16 (v : BitVec 128) (j : Fin 8) : BitVec 16 := (v >>> (j.val * 16)).truncate 16

/-- Lane packing of the `for i in [0:8]` loops of the 8H instructions. -/
def pack8h (t : Nat → BitVec 128) : BitVec 128 :=
  0#128 ||| t 0 <<< (0 * 16) ||| t 1 <<< (1 * 16) ||| t 2 <<< (2 * 16) ||| t 3 <<< (3 * 16) |||
    t 4 <<< (4 * 16) ||| t 5 <<< (5 * 16) ||| t 6 <<< (6 * 16) ||| t 7 <<< (7 * 16)

theorem zipSimdLanes_8h (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 16 vn vm f =
      pack8h (fun i => f ((vn >>> (i * 16)) &&& ((1#128 <<< 16) - 1#128))
        ((vm >>> (i * 16)) &&& ((1#128 <<< 16) - 1#128)) &&& ((1#128 <<< 16) - 1#128)) := by
  simp only [zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem zipSimdLanes_8b (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes false 8 vn vm f =
      pack8 (fun i => f ((vn >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128))
        ((vm >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)) &&& ((1#128 <<< 8) - 1#128)) := by
  simp only [zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem lane16_pack8h (t : Nat → BitVec 128) (h : ∀ k, k < 8 → t k &&& 0xffff#128 = t k)
    (i : Fin 8) : lane16 (pack8h t) i = (t i.val).truncate 16 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  fin8_cases i <;> simp only [lane16, pack8h, Nat.reduceMul] <;> bv_decide

theorem shift_mask_eq_lane16 (v : BitVec 128) (i : Fin 8) :
    (v >>> (i.val * 16)) &&& ((1#128 <<< 16) - 1#128) = (lane16 v i).zeroExtend 128 := by
  fin8_cases i <;> simp only [lane16, Nat.reduceMul] <;> bv_decide

theorem lane16_zipSimdLanes (f : BitVec 128 → BitVec 128 → BitVec 128) (vn vm : BitVec 128)
    (i : Fin 8) :
    lane16 (zipSimdLanes true 16 vn vm f) i =
      (f ((lane16 vn i).zeroExtend 128) ((lane16 vm i).zeroExtend 128)).truncate 16 := by
  rw [zipSimdLanes_8h, lane16_pack8h _ (by intro k _; bv_decide), shift_mask_eq_lane16,
    shift_mask_eq_lane16]
  bv_decide

/-! ## Element-wise operations -/

theorem lane8_sub16 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (sub16 vn vm) i = lane8 vn i - lane8 vm i := by
  rw [sub16, lane8_zipSimdLanes]
  generalize lane8 vn i = x
  generalize lane8 vm i = y
  bv_decide

theorem lane8_add8 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (add8 vn vm) i = if i.val < 8 then lane8 vn i + lane8 vm i else 0#8 := by
  rw [add8, zipSimdLanes_8b, lane8_pack8 _ (by intro k _; bv_decide)]
  split
  · have e1 := shift_mask_eq_lane8 vn i
    have e2 := shift_mask_eq_lane8 vm i
    rw [e1, e2]
    generalize lane8 vn i = x
    generalize lane8 vm i = y
    bv_decide
  · rfl

theorem lane8_dup16 (x : BitVec 64) (i : Fin 16) : lane8 (dup16 x) i = x.truncate 8 := by
  have h := SimdJson.Proofs.NeonSteps.lane8_mapSimdLanes
    (fun _ => x.zeroExtend 128 &&& ((1#128 <<< 8) - 1#128)) 0#128 i
  rw [dup16, h]
  bv_decide

theorem lane8_mul16 (vn vm : BitVec 128) (i : Fin 16) :
    (lane8 (mulV 8 vn vm) i).toNat = (lane8 vn i).toNat * (lane8 vm i).toNat % 256 := by
  rw [mulV, lane8_zipSimdLanes]
  generalize lane8 vn i = x
  generalize lane8 vm i = y
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_mul]
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show y.toNat < 2 ^ 128 by omega), Nat.mod_mod_of_dvd _ (by decide)]

theorem lane16_mul8h (vn vm : BitVec 128) (i : Fin 8) :
    (lane16 (mulV 16 vn vm) i).toNat = (lane16 vn i).toNat * (lane16 vm i).toNat % 65536 := by
  rw [mulV, lane16_zipSimdLanes]
  generalize lane16 vn i = x
  generalize lane16 vm i = y
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_mul]
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show y.toNat < 2 ^ 128 by omega), Nat.mod_mod_of_dvd _ (by decide)]

theorem lane32_mul4s (vn vm : BitVec 128) (i : Fin 4) :
    (lane32 (mulV 32 vn vm) i).toNat = (lane32 vn i).toNat * (lane32 vm i).toNat % 2 ^ 32 := by
  rw [mulV, lane32_zipSimdLanes]
  generalize lane32 vn i = x
  generalize lane32 vm i = y
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_mul]
  have hx := x.isLt
  have hy := y.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show y.toNat < 2 ^ 128 by omega), Nat.mod_mod_of_dvd _ (by decide)]

end SimdJson.Stage2.NumMant
