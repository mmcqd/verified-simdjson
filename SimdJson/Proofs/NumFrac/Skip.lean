import SimdJson.Proofs.NumMant.Steps

/-!
# Number mantissa, fraction paths: skipping the point

The fraction paths build their `tbl` indices as `iota + delta`, then `cmge` against
`dup(il)` and `sub` (adding one to every index at or after the point). Here: the instructions
(`cmge.16b`, `cmge.8b`, `sub.8b`), their lanes, and the byte reader with the point removed.
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib SimdJson.Spec SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes)
open SimdJson.Proofs.NeonSteps (lane8 lane64 pack8 lane8_zipSimdLanes shift_mask_eq_lane8
  lane8_pack8)

/-- `cmge.16b` (signed `≥` per byte). -/
def cmge16 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true 8 vn vm (fun a b =>
    if BitVec.ule (b ^^^ 1#128 <<< (8 - 1)) (a ^^^ 1#128 <<< (8 - 1)) then (1#128 <<< 8) - 1#128
    else 0#128)

/-- `cmge.8b`. -/
def cmge8 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes false 8 vn vm (fun a b =>
    if BitVec.ule (b ^^^ 1#128 <<< (8 - 1)) (a ^^^ 1#128 <<< (8 - 1)) then (1#128 <<< 8) - 1#128
    else 0#128)

/-- `sub.8b`. -/
def sub8 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes false 8 vn vm (fun a b => a - b)

theorem exec_cmge16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 0#2 rm 0b00111#5 rn rd) s =
      (s.writeVReg128 rd (cmge16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem exec_cmge8 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame false false 0#2 rm 0b00111#5 rn rd) s =
      (s.writeVReg128 rd (cmge8 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem exec_sub8 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame false true 0#2 rm 0b10000#5 rn rd) s =
      (s.writeVReg128 rd (sub8 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem lane8_cmge16 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (cmge16 vn vm) i = if (lane8 vm i).sle (lane8 vn i) then 0xff#8 else 0#8 := by
  rw [cmge16, lane8_zipSimdLanes]
  generalize lane8 vn i = x
  generalize lane8 vm i = y
  by_cases h : y.sle x
  · rw [if_pos h, if_pos (by bv_decide)]; rfl
  · rw [if_neg h, if_neg (by bv_decide)]; rfl

theorem lane8_cmge8 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (cmge8 vn vm) i =
      if i.val < 8 then (if (lane8 vm i).sle (lane8 vn i) then 0xff#8 else 0#8) else 0#8 := by
  rw [cmge8, zipSimdLanes_8b, lane8_pack8 _ (by intro k _; split <;> bv_decide)]
  split
  · rw [shift_mask_eq_lane8 vn i, shift_mask_eq_lane8 vm i]
    generalize lane8 vn i = x
    generalize lane8 vm i = y
    by_cases h : y.sle x
    · rw [if_pos h, if_pos (by bv_decide)]; rfl
    · rw [if_neg h, if_neg (by bv_decide)]; rfl
  · rfl

theorem lane8_sub8 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (sub8 vn vm) i = if i.val < 8 then lane8 vn i - lane8 vm i else 0#8 := by
  rw [sub8, zipSimdLanes_8b, lane8_pack8 _ (by intro k _; bv_decide)]
  split
  · rw [shift_mask_eq_lane8 vn i, shift_mask_eq_lane8 vm i]
    generalize lane8 vn i = x
    generalize lane8 vm i = y
    bv_decide
  · rfl

theorem skip8_bv (x y : BitVec 8) (hy : y.ult 128#8 = true) :
    x - (if y.sle x then 0xff#8 else 0#8) =
      if (x.ult 128#8 && y.ule x) = true then x + 1#8 else x := by
  by_cases h : (x.ult 128#8 && y.ule x) = true
  · rw [if_pos h, if_pos (by bv_decide)]; bv_decide
  · rw [if_neg h, if_neg (by bv_decide)]; bv_decide

/-- **One lane of the skipped index**: `x`, plus one when `0 ≤ x` (signed) and `il ≤ x`. -/
theorem skip8_toNat (x y : BitVec 8) (hy : y.toNat < 128) :
    (x - (if y.sle x then 0xff#8 else 0#8)).toNat =
      if x.toNat < 128 ∧ y.toNat ≤ x.toNat then x.toNat + 1 else x.toNat := by
  rw [skip8_bv x y (by simp [BitVec.ult]; omega)]
  by_cases h : x.toNat < 128 ∧ y.toNat ≤ x.toNat
  · rw [if_pos (by simp [BitVec.ult, BitVec.ule]; omega), if_pos h, BitVec.toNat_add]
    simp; omega
  · rw [if_neg (by simp [BitVec.ult, BitVec.ule]; omega), if_neg h]

/-- The bytes at `D` with the point at `D + il` removed: digit number `j` of the mantissa. -/
def skipRd (rd : Nat → UInt8) (D il : Nat) (j : Nat) : UInt8 :=
  rd (D + if j < il then j else j + 1)

theorem decVal_congr (rd rd' : Nat → UInt8) (a a' n : Nat)
    (h : ∀ j, j < n → rd (a + j) = rd' (a' + j)) : decVal rd a n = decVal rd' a' n := by
  unfold decVal
  apply foldl_congr_mem
  intro i hi acc
  rw [List.mem_range] at hi
  rw [h i hi]

/-- The value of the mantissa digits with the point removed. -/
theorem decVal_skip (rd : Nat → UInt8) (D il f : Nat) :
    decVal (skipRd rd D il) 0 (il + f) = decVal rd D il * 10 ^ f + decVal rd (D + il + 1) f := by
  rw [decVal_add, decVal_congr (skipRd rd D il) rd 0 D il (fun j hj => by simp [skipRd, hj]),
    decVal_congr (skipRd rd D il) rd (0 + il) (D + il + 1) f (fun j hj => by
      simp only [skipRd]
      rw [if_neg (by omega)]; congr 1; omega)]

end SimdJson.Stage2.NumFrac
