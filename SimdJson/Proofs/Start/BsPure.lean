import SimdJson.Proofs.Start.Bs
import SimdJson.Proofs.StringEsc.Bitmap

/-!
# Stage 2 entry: the first backslash, purely

`st_x8` (what the prologue leaves in `x8`) computed from `bs_start = firstBsBlockOffset input`
and that block's bitmap word is the first backslash `firstBackslash (inputOf input) 0`, in the
form `Inv.x8` wants.
-/

namespace SimdJson.Stage2

open Arm64 SimdJson.Spec SimdJson.Model.Stage2
open SimdJson.Stage2.StringEsc (ctz ctz_eq bsw_bit byte_inputOf bsAt)

theorem st_inputOf_size (input : ByteArray) : (inputOf input).bytes.size = input.size := rfl

theorem st_bs_some (input : ByteArray) (i : Nat)
    (h : (List.range input.size).find? (fun i => input.get! i == 0x5c) = some i) :
    i < input.size ∧ byte (inputOf input) i = 0x5c ∧
      (∀ j, j < i → byte (inputOf input) j ≠ 0x5c) ∧ firstBackslash (inputOf input) 0 = i := by
  rw [List.find?_range_eq_some] at h
  obtain ⟨hp, hmem, hmin⟩ := h
  have hi : i < input.size := List.mem_range.mp hmem
  have hb : byte (inputOf input) i = 0x5c := by
    rw [← byte_inputOf input i hi]; simpa using hp
  have hlt : ∀ j, j < i → byte (inputOf input) j ≠ 0x5c := by
    intro j hj
    rw [← byte_inputOf input j (by omega)]
    have := hmin j hj
    simpa using this
  refine ⟨hi, hb, hlt, ?_⟩
  unfold firstBackslash
  have hf : (List.range ((inputOf input).bytes.size - 0)).find?
      (fun d => byte (inputOf input) (0 + d) == 0x5c) = some i := by
    rw [List.find?_range_eq_some]
    refine ⟨by simpa using hb, List.mem_range.mpr (by rw [st_inputOf_size]; omega), ?_⟩
    intro j hj; simpa using hlt j hj
  rw [hf]; simp

theorem st_bs_none (input : ByteArray)
    (h : (List.range input.size).find? (fun i => input.get! i == 0x5c) = none) :
    firstBackslash (inputOf input) 0 = input.size := by
  rw [List.find?_range_eq_none] at h
  unfold firstBackslash
  have hf : (List.range ((inputOf input).bytes.size - 0)).find?
      (fun d => byte (inputOf input) (0 + d) == 0x5c) = none := by
    rw [List.find?_range_eq_none]
    intro j hj
    rw [st_inputOf_size] at hj
    have := h j (by omega)
    rw [byte_inputOf input j (by omega)] at this
    simpa using this
  rw [hf]; rfl

/-- `bs_start` is `-1` or the offset of a block inside the input. -/
theorem st_bs_block (input : ByteArray) (hsz : input.size < 2 ^ 31)
    (hB : firstBsBlockOffset input ≠ -1#64) :
    ((firstBsBlockOffset input) >>> 6).toNat < (input.size + 63) / 64 := by
  unfold firstBsBlockOffset at hB ⊢
  split
  · rename_i i h
    have := (st_bs_some input i h).1
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow]
    omega
  · rename_i h; rw [h] at hB; exact absurd rfl hB

/-- **The prologue's `x8`** is the first backslash, as `Inv.x8` states it. -/
theorem st_x8_correct (input : ByteArray) (buf W : BitVec 64) (hsz : input.size < 2 ^ 31)
    (hW : firstBsBlockOffset input ≠ -1#64 →
      W = bsBitmapWord input ((firstBsBlockOffset input) >>> 6).toNat) :
    let bs := firstBackslash (inputOf input) 0
    let x8 := st_x8 buf (BitVec.ofNat 64 input.size) (firstBsBlockOffset input) W
    (bs < input.size ∧ x8.toNat = bs) ∨ (bs = input.size ∧ input.size ≤ x8.toNat) := by
  intro bs x8
  cases hfind : (List.range input.size).find? (fun i => input.get! i == 0x5c) with
  | none =>
    have hB : firstBsBlockOffset input = -1#64 := by
      unfold firstBsBlockOffset; rw [hfind]; rfl
    right
    refine ⟨st_bs_none input hfind, ?_⟩
    simp only [x8, st_x8, hB, ↓reduceIte]
    rw [show buf + BitVec.ofNat 64 input.size - buf = BitVec.ofNat 64 input.size by bv_omega]
    simp; omega
  | some i =>
    obtain ⟨hi, hb, hlt, hfb⟩ := st_bs_some input i hfind
    have hB : firstBsBlockOffset input = BitVec.ofNat 64 (64 * (i / 64)) := by
      unfold firstBsBlockOffset; rw [hfind]
    have hne : firstBsBlockOffset input ≠ -1#64 := by
      rw [hB]; intro h
      have := congrArg BitVec.toNat h
      simp at this; omega
    have hk : ((firstBsBlockOffset input) >>> 6).toNat = i / 64 := by
      rw [hB, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow]
      omega
    have hW' := hW hne
    rw [hk] at hW'
    have hctz : ctz W = i % 64 := by
      apply ctz_eq W (i % 64) (by omega)
      · rw [hW', bsw_bit input _ _ (by omega)]
        simp only [bsAt, show 64 * (i / 64) + i % 64 = i by omega, hb]
        simp [hi]
      · intro j hj
        rw [hW', bsw_bit input _ _ (by omega)]
        have := hlt (64 * (i / 64) + j) (by omega)
        simp only [bsAt]
        simp [this]
    left
    refine ⟨by omega, ?_⟩
    simp only [x8, st_x8, if_neg hne, bs, hfb]
    rw [hB, show countLeadingZeros (reverseBits W) = ctz W from rfl, hctz]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

end SimdJson.Stage2
