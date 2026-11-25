import SimdJson.Proofs.StringSlow.LongFacts

/-!
# The string buffer after `.Lstring_copy_long`

Length prefix (`str w12`), the copied content (`blit`), the NUL: the first bytes are the model's.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S inputOf byte le32)

theorem inBuf_getD (c : Call) (i : Nat) (hi : i < c.input.size) :
    (inBuf c).getD i 0#8 = (c.input.data[i]'(by simpa using hi)).toBitVec := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by
    simp [SimdJson.Proofs.Stage1Bridge.inputBytes_length]; omega)]
  simp [SimdJson.Proofs.Stage1Bridge.inputBytes, hi]

theorem le32_byte (len k : Nat) (hk : k < 4) (hlen : len < 2 ^ 32) :
    ((BitVec.ofNat 64 len).truncate 32).extractLsb' (8 * k) 8 =
      ((le32 len)[k]'(by simp [le32]; omega)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl <;>
    simp [le32, Nat.shiftRight_eq_div_pow] <;> omega

theorem getElem?_eq_getD (l : List (BitVec 8)) (i : Nat) (h : i < l.length) :
    l[i]? = some (l.getD i 0#8) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- The string buffer after the length prefix, a copy of at least `len` bytes, and the NUL. -/
theorem long_str (c : Call) (old : List (BitVec 8)) (A : Array UInt8) (a len L : Nat)
    (content : List UInt8)
    (hold : ∀ i (h : i < A.size), old[i]? = some (A[i]).toBitVec)
    (hlen32 : len < 2 ^ 32) (hL : len ≤ L) (hcap : A.size + 4 + L ≤ old.length)
    (hcap2 : A.size + 4 + len + 1 ≤ old.length) (hc : content.length = len)
    (hcont : ∀ t (h : t < len), (inBuf c).getD (a + t) 0#8 = (content[t]'(by omega)).toBitVec) :
    ∀ i (h : i < (A ++ (le32 len ++ content ++ [0]).toArray).size),
      (ByteSlice.write8 (blit (ByteSlice.write32 old A.size ((BitVec.ofNat 64 len).truncate 32))
        (inBuf c) (A.size + 4) a L) (A.size + 4 + len) 0#8)[i]? =
        some ((A ++ (le32 len ++ content ++ [0]).toArray)[i]).toBitVec := by
  intro i h
  have h4 := ByteSlice.write32_length old A.size ((BitVec.ofNat 64 len).truncate 32) (by omega)
  have hb := blit_length (ByteSlice.write32 old A.size ((BitVec.ofNat 64 len).truncate 32))
    (inBuf c) (A.size + 4) a L
  have hsz : (A ++ (le32 len ++ content ++ [0]).toArray).size = A.size + 4 + len + 1 := by
    simp [le32, hc]; omega
  rw [hsz] at h
  rw [getElem?_eq_getD _ _ (by rw [ByteSlice.write8_length _ _ _ (by omega), hb, h4]; omega),
    ByteSlice.getD_write8 _ _ _ _ _ (by omega), getD_blit _ _ _ _ _ _ (by omega),
    ByteSlice.getD_write32 _ _ _ _ _ (by omega)]
  by_cases h1 : i < A.size
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Array.getElem_append_left h1]
    have := hold i h1
    rw [getElem?_eq_getD _ _ (by omega)] at this
    exact this
  · rw [Array.getElem_append_right (by omega), List.getElem_toArray]
    by_cases h2 : i < A.size + 4
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        List.getElem_append_left (by simp [le32]; omega),
        List.getElem_append_left (by simp [le32]; omega), le32_byte len _ (by omega) hlen32]
    · have hl : (le32 len).length = 4 := by simp [le32]
      by_cases h3 : i < A.size + 4 + len
      · rw [if_neg (by omega), if_pos (by omega),
          List.getElem_append_left (by simp [hl, hc]; omega),
          List.getElem_append_right (by simp [hl]; omega), hcont _ (by omega)]
        simp only [hl]
        congr 2
      · rw [if_pos (by omega), List.getElem_append_right (by simp [hl, hc]; omega)]
        simp

theorem content_length (c : Call) (a len : Nat) (h : a + len ≤ c.input.size) :
    (c.input.data.extract a (a + len)).toList.length = len := by
  simp; omega

theorem content_getElem (c : Call) (a len t : Nat) (h : a + len ≤ c.input.size) (ht : t < len) :
    (inBuf c).getD (a + t) 0#8 =
      ((c.input.data.extract a (a + len)).toList[t]'(by rw [content_length c a len h]; exact ht)).toBitVec := by
  rw [inBuf_getD c _ (by omega)]
  simp

theorem long_ctrl (c : Call) (a len : Nat) (v : BitVec 128) (P : Nat → Prop)
    (hP : ∀ t, t < len → P t) (hv : Low v ↔ CtrlIn (inBuf c) a len P) (ha : a + len ≤ c.input.size) :
    Low v ↔ ((c.input.data.extract a (a + len)).toList.any (· < 0x20)) = true := by
  rw [hv, List.any_eq_true]
  unfold CtrlIn
  constructor
  · rintro ⟨t, ht, _, hlt⟩
    refine ⟨_, List.getElem_mem (by rw [content_length c a len ha]; exact ht), ?_⟩
    rw [content_getElem c a len t ha ht] at hlt
    simpa [UInt8.lt_iff_toNat_lt] using hlt
  · rintro ⟨x, hx, hlt⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [content_length c a len ha] at ht
    refine ⟨t, ht, hP t ht, ?_⟩
    rw [content_getElem c a len t ha ht]
    simpa [UInt8.lt_iff_toNat_lt] using hlt

end SimdJson.Stage2
