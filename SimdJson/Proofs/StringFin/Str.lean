import SimdJson.Proofs.StringFin.Done

/-!
# `.Lstring_slow`, escape path: the string buffer at the end

The length prefix and the NUL written by `.Lu_done` around the decoded bytes the loop left
(`sl_Mem.out`): the first bytes are the model's `pushString`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S inputOf byte le32)

theorem sf_str (old : List (BitVec 8)) (A : Array UInt8) (out : List UInt8)
    (hpre : ∀ j (h : j < A.size), old.getD j 0#8 = (A[j]).toBitVec)
    (hout : ∀ t (h : t < out.length), old.getD (A.size + 4 + t) 0#8 = (out[t]).toBitVec)
    (hlen32 : out.length < 2 ^ 32) (hcap : A.size + 4 + out.length + 1 ≤ old.length) :
    ∀ i (h : i < (A ++ (le32 out.length ++ out ++ [0]).toArray).size),
      (ByteSlice.write8 (ByteSlice.write32 old A.size ((BitVec.ofNat 64 out.length).truncate 32))
        (A.size + 4 + out.length) 0#8)[i]? =
        some ((A ++ (le32 out.length ++ out ++ [0]).toArray)[i]).toBitVec := by
  intro i h
  have h4 := ByteSlice.write32_length old A.size ((BitVec.ofNat 64 out.length).truncate 32) (by omega)
  have hsz : (A ++ (le32 out.length ++ out ++ [0]).toArray).size = A.size + 4 + out.length + 1 := by
    simp [le32]; omega
  rw [hsz] at h
  rw [getElem?_eq_getD _ _ (by rw [ByteSlice.write8_length _ _ _ (by omega), h4]; omega),
    ByteSlice.getD_write8 _ _ _ _ _ (by omega), ByteSlice.getD_write32 _ _ _ _ _ (by omega)]
  by_cases h1 : i < A.size
  · rw [if_neg (by omega), if_neg (by omega), Array.getElem_append_left h1]
    rw [hpre i h1]
  · rw [Array.getElem_append_right (by omega), List.getElem_toArray]
    by_cases h2 : i < A.size + 4
    · rw [if_neg (by omega), if_pos (by omega),
        List.getElem_append_left (by simp [le32]; omega),
        List.getElem_append_left (by simp [le32]; omega), le32_byte out.length _ (by omega) hlen32]
    · have hl : (le32 out.length).length = 4 := by simp [le32]
      by_cases h3 : i < A.size + 4 + out.length
      · rw [if_neg (by omega), if_neg (by omega),
          List.getElem_append_left (by simp [hl]; omega),
          List.getElem_append_right (by simp [hl]; omega)]
        have := hout (i - A.size - 4) (by omega)
        rw [show A.size + 4 + (i - A.size - 4) = i by omega] at this
        rw [this]
        simp only [hl]
      · rw [if_pos (by omega), List.getElem_append_right (by simp [hl]; omega)]
        simp

end SimdJson.Stage2
