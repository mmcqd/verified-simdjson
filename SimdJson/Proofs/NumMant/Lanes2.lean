import SimdJson.Proofs.NumMant.Lanes

/-!
# Number mantissa: lanes of the pairwise, narrowing and table instructions
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib
open SimdJson.Proofs.NeonSteps (lane8 lane32 lane64 pack16 pack8 pack4 shift_mask_eq_lane8
  shift_mask_eq_lane32 lane8_pack16 lane32_pack4 lane8_pack8)

local macro "fin8_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
             rcases hcases with h | h | h | h | h | h | h | h <;> subst h))

local macro "fin4_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
             rcases hcases with h | h | h | h <;> subst h))

theorem fv4_1 : ((1 : Fin 4) : Nat) = 1 := rfl
theorem fv4_2 : ((2 : Fin 4) : Nat) = 2 := rfl
theorem fv4_3 : ((3 : Fin 4) : Nat) = 3 := rfl
theorem fv8_1 : ((1 : Fin 8) : Nat) = 1 := rfl
theorem fv8_2 : ((2 : Fin 8) : Nat) = 2 := rfl
theorem fv8_3 : ((3 : Fin 8) : Nat) = 3 := rfl
theorem fv8_4 : ((4 : Fin 8) : Nat) = 4 := rfl
theorem fv8_5 : ((5 : Fin 8) : Nat) = 5 := rfl
theorem fv8_6 : ((6 : Fin 8) : Nat) = 6 := rfl
theorem fv8_7 : ((7 : Fin 8) : Nat) = 7 := rfl

theorem ofInt_natCast_add (a b : BitVec 128) :
    BitVec.ofInt 128 (Int.ofNat a.toNat + Int.ofNat b.toNat) = a + b := by
  rw [show Int.ofNat a.toNat + Int.ofNat b.toNat = ((a.toNat + b.toNat : Nat) : Int) by simp,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

theorem simdLaneUInt_eq (esize : Nat) (x : BitVec 128) :
    simdLaneUInt esize x = Int.ofNat (x &&& ((1#128 <<< esize) - 1#128)).toNat := rfl

theorem uaddlp8_eq (v : BitVec 128) :
    uaddlp 8 v = pack8h (fun e =>
      (((v >>> (2 * e * 8)) &&& 0xff#128) + ((v >>> ((2 * e + 1) * 8)) &&& 0xff#128)) &&&
        0xffff#128) := by
  simp only [uaddlp, intToSimdLane, simdLaneUInt_eq, ofInt_natCast_add, getSimdLane]
  simp only [List.range, List.range.loop, List.foldl, pack8h]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv]
  bv_decide

theorem lane16_uaddlp8 (v : BitVec 128) (j : Fin 8) :
    lane16 (uaddlp 8 v) j =
      (lane8 v ⟨2 * j.val, by omega⟩).zeroExtend 16 +
        (lane8 v ⟨2 * j.val + 1, by omega⟩).zeroExtend 16 := by
  rw [uaddlp8_eq, lane16_pack8h _ (by intro k _; bv_decide)]
  fin8_cases j <;> simp only [lane8, Nat.reduceMul, Nat.reduceAdd] <;> bv_decide

theorem uaddlp16_eq (v : BitVec 128) :
    uaddlp 16 v = pack4 (fun e =>
      (((v >>> (2 * e * 16)) &&& 0xffff#128) + ((v >>> ((2 * e + 1) * 16)) &&& 0xffff#128)) &&&
        0xffffffff#128) := by
  simp only [uaddlp, intToSimdLane, simdLaneUInt_eq, ofInt_natCast_add, getSimdLane]
  simp only [List.range, List.range.loop, List.foldl, pack4]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv]
  bv_decide

theorem lane32_uaddlp16 (v : BitVec 128) (k : Fin 4) :
    lane32 (uaddlp 16 v) k =
      (lane16 v ⟨2 * k.val, by omega⟩).zeroExtend 32 +
        (lane16 v ⟨2 * k.val + 1, by omega⟩).zeroExtend 32 := by
  rw [uaddlp16_eq, lane32_pack4 _ (by intro k _; bv_decide)]
  fin4_cases k <;> simp only [lane16, Nat.reduceMul, Nat.reduceAdd] <;> bv_decide

theorem addp4_eq (vn vm : BitVec 128) :
    addp4 vn vm = pack4 (fun i =>
      (getSimdLane (if i < 2 then vn else vm) 32 (2 * (if i < 2 then i else i - 2)) +
        getSimdLane (if i < 2 then vn else vm) 32 (2 * (if i < 2 then i else i - 2) + 1)) &&&
          ((1#128 <<< 32) - 1#128)) := by
  simp only [addp4, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem lane32_addp4_0 (v : BitVec 128) :
    lane32 (addp4 v v) 0 = lane32 v 0 + lane32 v 1 := by
  rw [addp4_eq, lane32_pack4 _ (by intro k _; bv_decide)]
  simp only [lane32, getSimdLane, Fin.val_zero, Nat.reduceMul, Nat.reduceLT, ite_true,
    Nat.reduceAdd, fv4_1, fv4_2, fv4_3, fv8_1, fv8_2, fv8_3, fv8_4, fv8_5, fv8_6, fv8_7]
  bv_decide

theorem lane32_addp4_1 (v : BitVec 128) :
    lane32 (addp4 v v) 1 = lane32 v 2 + lane32 v 3 := by
  rw [addp4_eq, lane32_pack4 _ (by intro k _; bv_decide)]
  simp only [lane32, getSimdLane, Fin.val_one, Fin.isValue, Nat.reduceMul, Nat.reduceLT, ite_true,
    Nat.reduceAdd, fv4_1, fv4_2, fv4_3, fv8_1, fv8_2, fv8_3, fv8_4, fv8_5, fv8_6, fv8_7]
  bv_decide

theorem lane64_zero_eq32 (v : BitVec 128) : lane64 v 0 = lane32 v 1 ++ lane32 v 0 := by
  simp only [lane64, lane32, Fin.val_zero, Fin.val_one, Nat.reduceMul]
  bv_decide

theorem lane16_eq8 (v : BitVec 128) (j : Fin 8) :
    lane16 v j = lane8 v ⟨2 * j.val + 1, by omega⟩ ++ lane8 v ⟨2 * j.val, by omega⟩ := by
  fin8_cases j <;> simp only [lane16, lane8, Nat.reduceMul, Nat.reduceAdd] <;> bv_decide

theorem ofInt_div16 (x : BitVec 128) :
    BitVec.ofInt 128 (Int.ofNat x.toNat / Int.ofNat (1 <<< 4)) = x >>> 4 := by
  rw [show Int.ofNat x.toNat / Int.ofNat (1 <<< 4) = ((x.toNat / 16 : Nat) : Int) by
    simp [Nat.shiftLeft_eq] <;> omega, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem aslRShr_4 (z : Int) : aslRShr z 4 false = z / Int.ofNat (1 <<< 4) := rfl

/-- `shrn.8b #4` in closed form: byte `e` of the result is halfword `e` shifted right by 4. -/
theorem lane64_shrn4 (v : BitVec 128) :
    lane64 (shrn4 v) 0 =
      (lane16 v 7 >>> 4).truncate 8 ++ (lane16 v 6 >>> 4).truncate 8 ++
       (lane16 v 5 >>> 4).truncate 8 ++ (lane16 v 4 >>> 4).truncate 8 ++
       (lane16 v 3 >>> 4).truncate 8 ++ (lane16 v 2 >>> 4).truncate 8 ++
       (lane16 v 1 >>> 4).truncate 8 ++ (lane16 v 0 >>> 4).truncate 8 := by
  simp only [shrn4, narrowSimdLanes, intToSimdLane, aslRShr_4, simdLaneUInt_eq, ofInt_div16,
    getSimdLane, Bool.false_eq_true, ite_false]
  simp only [List.range, List.range.loop, List.foldl]
  simp only [lane64, lane16, Fin.val_zero, fv4_1, fv4_2, fv4_3, fv8_1, fv8_2, fv8_3, fv8_4, fv8_5, fv8_6, fv8_7, Nat.reduceMul,
    Nat.reduceDiv, Nat.reduceAdd]
  bv_decide

theorem tblN16_eq (R : BitVec 5 → BitVec 128) (rn : BitVec 5) (idxV : BitVec 128) :
    tblN 16 1 R rn idxV = pack16 (fun i =>
      if ((idxV >>> (i * 8)) &&& 0xff#128).toNat < 16 * (1 + 1) then
        (R (rn + BitVec.ofNat 5 (((idxV >>> (i * 8)) &&& 0xff#128).toNat / 16)) >>>
          ((((idxV >>> (i * 8)) &&& 0xff#128).toNat % 16) * 8)) &&& 0xff#128
      else 0#128) := by
  simp only [tblN, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem tblN8_eq (R : BitVec 5 → BitVec 128) (rn : BitVec 5) (idxV : BitVec 128) :
    tblN 8 1 R rn idxV = pack8 (fun i =>
      if ((idxV >>> (i * 8)) &&& 0xff#128).toNat < 16 * (1 + 1) then
        (R (rn + BitVec.ofNat 5 (((idxV >>> (i * 8)) &&& 0xff#128).toNat / 16)) >>>
          ((((idxV >>> (i * 8)) &&& 0xff#128).toNat % 16) * 8)) &&& 0xff#128
      else 0#128) := by
  simp only [tblN, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem tbl_mask (R : BitVec 5 → BitVec 128) (rn : BitVec 5) (idxV : BitVec 128) (k : Nat) :
    (if ((idxV >>> (k * 8)) &&& 0xff#128).toNat < 16 * (1 + 1) then
        (R (rn + BitVec.ofNat 5 (((idxV >>> (k * 8)) &&& 0xff#128).toNat / 16)) >>>
          ((((idxV >>> (k * 8)) &&& 0xff#128).toNat % 16) * 8)) &&& 0xff#128
      else 0#128) &&& 0xff#128 =
    (if ((idxV >>> (k * 8)) &&& 0xff#128).toNat < 16 * (1 + 1) then
        (R (rn + BitVec.ofNat 5 (((idxV >>> (k * 8)) &&& 0xff#128).toNat / 16)) >>>
          ((((idxV >>> (k * 8)) &&& 0xff#128).toNat % 16) * 8)) &&& 0xff#128
      else 0#128) := by
  split
  · generalize (R (rn + BitVec.ofNat 5 (((idxV >>> (k * 8)) &&& 0xff#128).toNat / 16)) >>>
          ((((idxV >>> (k * 8)) &&& 0xff#128).toNat % 16) * 8)) = y
    bv_decide
  · bv_decide

/-- The selected table byte of lane `i` of a two-register `tbl`. -/
def tblSel (R : BitVec 5 → BitVec 128) (rn : BitVec 5) (k : Nat) : BitVec 8 :=
  if h : k < 32 then lane8 (R (rn + BitVec.ofNat 5 (k / 16))) ⟨k % 16, Nat.mod_lt _ (by omega)⟩
  else 0#8

theorem tbl_lane_val (R : BitVec 5 → BitVec 128) (rn : BitVec 5) (idxV : BitVec 128) (i : Fin 16) :
    (if ((idxV >>> (i.val * 8)) &&& 0xff#128).toNat < 16 * (1 + 1) then
        (R (rn + BitVec.ofNat 5 (((idxV >>> (i.val * 8)) &&& 0xff#128).toNat / 16)) >>>
          ((((idxV >>> (i.val * 8)) &&& 0xff#128).toNat % 16) * 8)) &&& 0xff#128
      else 0#128).truncate 8 = tblSel R rn (lane8 idxV i).toNat := by
  have hidx : ((idxV >>> (i.val * 8)) &&& 0xff#128).toNat = (lane8 idxV i).toNat := by
    rw [SimdJson.Proofs.NeonSteps.shift_and_ff_eq_lane8]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := (lane8 idxV i).isLt
    omega
  rw [hidx]
  unfold tblSel
  generalize (lane8 idxV i).toNat = k
  by_cases hk : k < 32
  · rw [if_pos (by omega), dif_pos hk]
    have e := SimdJson.Proofs.NeonSteps.shift_and_ff_eq_lane8
      (R (rn + BitVec.ofNat 5 (k / 16))) ⟨k % 16, Nat.mod_lt _ (by omega)⟩
    simp only at e
    rw [e]
    generalize lane8 (R (rn + BitVec.ofNat 5 (k / 16))) ⟨k % 16, Nat.mod_lt _ (by omega)⟩ = y
    bv_decide
  · rw [if_neg (by omega), dif_neg hk]
    rfl

theorem lane8_tblN16 (R : BitVec 5 → BitVec 128) (rn : BitVec 5) (idxV : BitVec 128)
    (i : Fin 16) : lane8 (tblN 16 1 R rn idxV) i = tblSel R rn (lane8 idxV i).toNat := by
  rw [tblN16_eq, lane8_pack16 _ (fun k _ => tbl_mask R rn idxV k)]
  exact tbl_lane_val R rn idxV i

theorem lane8_tblN8 (R : BitVec 5 → BitVec 128) (rn : BitVec 5) (idxV : BitVec 128)
    (i : Fin 16) : lane8 (tblN 8 1 R rn idxV) i =
      if i.val < 8 then tblSel R rn (lane8 idxV i).toNat else 0#8 := by
  rw [tblN8_eq, lane8_pack8 _ (fun k _ => tbl_mask R rn idxV k)]
  split
  · exact tbl_lane_val R rn idxV i
  · rfl

end SimdJson.Stage2.NumMant
