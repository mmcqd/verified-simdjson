import SimdJson.Proofs.StrInline.Mem

/-!
# Stage 2 strings, inline copy: what the copy computes

Pure facts: the string-buffer bytes after the macro's four stores (`copyList`), the new running
minimum `v25`, and the model's `stringAt` on an escape-free string.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S inputOf byte stringAt pushString le32)
open SimdJson.Proofs.NeonSteps (lane8)

/-! ## The string buffer -/

/-- The string buffer after `str w12, [x5], #4; stp q0, q1, [x5]; strb wzr, [x5, x12]` with
    `x5 = strbuf + off`, `w12 = w`, `q0, q1` the 32 bytes of `src` from `o`, length `len`. -/
def copyList (old src : List (BitVec 8)) (off len o : Nat) (w : BitVec 32) : List (BitVec 8) :=
  ByteSlice.write8
    (ByteSlice.write64 (ByteSlice.write64 (ByteSlice.write64 (ByteSlice.write64
      (ByteSlice.write32 old off w)
      (off + 4) (ByteSlice.readLE src o 8)) (off + 4 + 8) (ByteSlice.readLE src (o + 8) 8))
      (off + 4 + 16) (ByteSlice.readLE src (o + 16) 8)) (off + 4 + 16 + 8)
      (ByteSlice.readLE src (o + 16 + 8) 8))
    (off + 4 + len) 0#8

theorem copyList_length (old src : List (BitVec 8)) (off len o : Nat) (w : BitVec 32)
    (h : off + 37 ≤ old.length) (hlen : len ≤ 32) :
    (copyList old src off len o w).length = old.length := by
  unfold copyList
  have l1 := ByteSlice.write32_length old off w (by omega)
  have l2 := ByteSlice.write64_length (ByteSlice.write32 old off w) (off + 4)
    (ByteSlice.readLE src o 8) (by omega)
  have l3 := ByteSlice.write64_length (ByteSlice.write64 (ByteSlice.write32 old off w) (off + 4)
    (ByteSlice.readLE src o 8)) (off + 4 + 8) (ByteSlice.readLE src (o + 8) 8) (by omega)
  have l4 := ByteSlice.write64_length (ByteSlice.write64 (ByteSlice.write64
    (ByteSlice.write32 old off w) (off + 4) (ByteSlice.readLE src o 8)) (off + 4 + 8)
    (ByteSlice.readLE src (o + 8) 8)) (off + 4 + 16) (ByteSlice.readLE src (o + 16) 8) (by omega)
  have l5 := ByteSlice.write64_length (ByteSlice.write64 (ByteSlice.write64 (ByteSlice.write64
    (ByteSlice.write32 old off w) (off + 4) (ByteSlice.readLE src o 8)) (off + 4 + 8)
    (ByteSlice.readLE src (o + 8) 8)) (off + 4 + 16) (ByteSlice.readLE src (o + 16) 8))
    (off + 4 + 16 + 8) (ByteSlice.readLE src (o + 16 + 8) 8) (by omega)
  rw [ByteSlice.write8_length, l5, l4, l3, l2, l1]
  rw [l5, l4, l3, l2, l1]; omega

theorem copyList_getD (old src : List (BitVec 8)) (off len o : Nat) (w : BitVec 32)
    (h : off + 37 ≤ old.length) (hlen : len ≤ 32) (i : Nat) (hi : i ≤ off + 4 + len) :
    (copyList old src off len o w).getD i 0#8 =
      if i < off then old.getD i 0#8
      else if i < off + 4 then w.extractLsb' (8 * (i - off)) 8
      else if i < off + 4 + len then src.getD (o + (i - off - 4)) 0#8
      else 0#8 := by
  unfold copyList
  have l1 := ByteSlice.write32_length old off w (by omega)
  have l2 := ByteSlice.write64_length (ByteSlice.write32 old off w) (off + 4)
    (ByteSlice.readLE src o 8) (by omega)
  have l3 := ByteSlice.write64_length (ByteSlice.write64 (ByteSlice.write32 old off w) (off + 4)
    (ByteSlice.readLE src o 8)) (off + 4 + 8) (ByteSlice.readLE src (o + 8) 8) (by omega)
  have l4 := ByteSlice.write64_length (ByteSlice.write64 (ByteSlice.write64
    (ByteSlice.write32 old off w) (off + 4) (ByteSlice.readLE src o 8)) (off + 4 + 8)
    (ByteSlice.readLE src (o + 8) 8)) (off + 4 + 16) (ByteSlice.readLE src (o + 16) 8) (by omega)
  have l5 := ByteSlice.write64_length (ByteSlice.write64 (ByteSlice.write64 (ByteSlice.write64
    (ByteSlice.write32 old off w) (off + 4) (ByteSlice.readLE src o 8)) (off + 4 + 8)
    (ByteSlice.readLE src (o + 8) 8)) (off + 4 + 16) (ByteSlice.readLE src (o + 16) 8))
    (off + 4 + 16 + 8) (ByteSlice.readLE src (o + 16 + 8) 8) (by omega)
  rw [ByteSlice.getD_write8 _ _ _ _ _ (by omega),
    ByteSlice.getD_write64 _ _ _ _ _ (by omega),
    ByteSlice.getD_write64 _ _ _ _ _ (by omega),
    ByteSlice.getD_write64 _ _ _ _ _ (by omega),
    ByteSlice.getD_write64 _ _ _ _ _ (by omega),
    ByteSlice.getD_write32 _ _ _ _ _ (by omega)]
  have hr : ∀ (o' j : Nat), j < 8 → (ByteSlice.readLE src o' 8).extractLsb' (8 * j) 8 =
      src.getD (o' + j) 0#8 := by
    intro o' j hj
    rw [ByteSlice.extractLsb'_readLE src o' 8 j (by omega), if_pos hj]
  rcases (show i < off ∨ (off ≤ i ∧ i < off + 4) ∨
      (off + 4 ≤ i ∧ i < off + 12 ∧ i < off + 4 + len) ∨
      (off + 12 ≤ i ∧ i < off + 20 ∧ i < off + 4 + len) ∨
      (off + 20 ≤ i ∧ i < off + 28 ∧ i < off + 4 + len) ∨
      (off + 28 ≤ i ∧ i < off + 4 + len) ∨ i = off + 4 + len by omega)
    with h | h | h | h | h | h | h
  all_goals simp (disch := omega) only [if_pos, if_neg]
  all_goals (rw [hr _ _ (by omega)]; exact congrArg (fun t => src.getD t 0#8) (by omega))

/-! ## The running minimum -/

theorem or_lt20 (x m : BitVec 8) (hm : m = 0x00#8 ∨ m = 0x20#8) :
    (x ||| m).toNat < 0x20 ↔ m = 0x00#8 ∧ x.toNat < 0x20 := by
  rcases hm with h | h <;> subst h
  · simp
  · constructor
    · intro hc
      have : (x ||| 0x20#8) < 0x20#8 := BitVec.lt_def.mpr hc
      exfalso; bv_decide
    · rintro ⟨h, _⟩; exact absurd h (by decide)

theorem lane8_or_readLE2 (bs ms : List (BitVec 8)) (o t : Nat) (i : Fin 16) :
    lane8 ((ByteSlice.readLE bs (o + 8) 8 ++ ByteSlice.readLE bs o 8) |||
      (ByteSlice.readLE ms (t + 8) 8 ++ ByteSlice.readLE ms t 8)) i =
      bs.getD (o + i.val) 0#8 ||| ms.getD (t + i.val) 0#8 := by
  rw [← lane8_readLE2 bs o i, ← lane8_readLE2 ms t i]
  exact lane8_or _ _ i

/-- **The new `v25`** (`orr v2, v0, v2; orr v3, v1, v3; umin v2, v2, v3; umin v25, v25, v2` with
    `v0, v1` the 32 bytes from `o` and `v2, v3` the mask from `32 - len`): it has a lane below
    `0x20` iff the old one had, or one of the first `len` bytes is below `0x20`. -/
theorem v25_after (v25 : BitVec 128) (src : List (BitVec 8)) (o len : Nat) (hlen : len ≤ 32) :
    (∃ i : Fin 16, (lane8 (umin16I v25 (umin16I
      ((ByteSlice.readLE src (o + 8) 8 ++ ByteSlice.readLE src o 8) |||
        (ByteSlice.readLE maskBytes (32 - len + 8) 8 ++ ByteSlice.readLE maskBytes (32 - len) 8))
      ((ByteSlice.readLE src (o + 16 + 8) 8 ++ ByteSlice.readLE src (o + 16) 8) |||
        (ByteSlice.readLE maskBytes (32 - len + 16 + 8) 8 ++
          ByteSlice.readLE maskBytes (32 - len + 16) 8)))) i).toNat < 0x20) ↔
    (∃ i : Fin 16, (lane8 v25 i).toNat < 0x20) ∨
      ∃ j, j < len ∧ (src.getD (o + j) 0#8).toNat < 0x20 := by
  have hm : ∀ t, t < 64 → maskBytes.getD t 0#8 = 0x00#8 ∨ maskBytes.getD t 0#8 = 0x20#8 := by
    intro t ht; rw [maskBytes_getD t ht]; split <;> simp
  have hm0 : ∀ t, t < 64 → (maskBytes.getD t 0#8 = 0x00#8 ↔ t < 32) := by
    intro t ht; rw [maskBytes_getD t ht]; split <;> simp_all
  simp only [lane8_umin16_lt, lane8_or_readLE2]
  constructor
  · rintro ⟨i, hi | hi | hi⟩
    · exact Or.inl ⟨i, hi⟩
    · rw [or_lt20 _ _ (hm _ (by omega)), hm0 _ (by omega)] at hi
      exact Or.inr ⟨i.val, by omega, hi.2⟩
    · rw [or_lt20 _ _ (hm _ (by omega)), hm0 _ (by omega)] at hi
      exact Or.inr ⟨16 + i.val, by omega, by rw [← Nat.add_assoc]; exact hi.2⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj, hb⟩)
    · exact ⟨i, Or.inl hi⟩
    · by_cases hj16 : j < 16
      · refine ⟨⟨j, hj16⟩, Or.inr (Or.inl ?_)⟩
        rw [or_lt20 _ _ (hm _ (by simp; omega)), hm0 _ (by simp; omega)]
        exact ⟨by simp; omega, hb⟩
      · refine ⟨⟨j - 16, by omega⟩, Or.inr (Or.inr ?_)⟩
        rw [or_lt20 _ _ (hm _ (by simp; omega)), hm0 _ (by simp; omega)]
        refine ⟨by simp; omega, ?_⟩
        simp only
        rw [show o + 16 + (j - 16) = o + j by omega]; exact hb

end SimdJson.Stage2
