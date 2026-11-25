import SimdJson.Proofs.StrInline.Pure

/-!
# Stage 2 strings, inline copy: the model side

`stringAt` on a string with no backslash before its closing quote, and how the bytes it appends
to the string buffer match what the inline copy wrote (`copyList`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S inputOf byte stringAt pushString le32)

/-- The content bytes of the string from `p` to its closing quote `q`. -/
abbrev contentOf (c : Call) (p q : Nat) : List UInt8 := (c.input.data.extract (p + 1) q).toList

theorem stringAt_inline (c : Call) (σ : S) (p : Nat) (hk : σ.k < c.indices.size)
    (hq : c.indices[σ.k] ≤ σ.bs) :
    stringAt (inputOf c.input) σ p =
      some (pushString { σ with k := σ.k + 1 } (contentOf c p c.indices[σ.k])
        ((contentOf c p c.indices[σ.k]).any (· < 0x20)) σ.bs) := by
  unfold stringAt
  rw [dif_pos (show σ.k < (inputOf c.input).idx.size from hk)]
  simp only [gt_iff_lt]
  rw [if_neg (show ¬ σ.bs < (inputOf c.input).idx[σ.k] from Nat.not_lt.mpr hq)]
  rfl

theorem contentOf_length (c : Call) (p q : Nat) (hq : q ≤ c.input.size) :
    (contentOf c p q).length = q - (p + 1) := by
  simp only [contentOf, Array.length_toList, Array.size_extract]
  have : c.input.data.size = c.input.size := rfl
  omega

theorem contentOf_getElem (c : Call) (p q j : Nat) (hj : j < (contentOf c p q).length) :
    (contentOf c p q)[j] = byte (inputOf c.input) (p + 1 + j) := by
  simp only [contentOf, Array.getElem_toList, Array.getElem_extract]
  simp only [contentOf, Array.length_toList, Array.size_extract] at hj
  have h' : p + 1 + j < c.input.data.size := by omega
  simp [byte, inputOf, Array.getD, h']
  intro h; exact absurd h (by have : c.input.data.size = c.input.size := rfl; omega)

theorem le32_getElem (n j : Nat) (hn : n < 256) (hj : j < (le32 n).length) :
    ((le32 n)[j]).toBitVec = (BitVec.ofNat 32 n).extractLsb' (8 * j) 8 := by
  simp only [le32, List.length_cons, List.length_nil] at hj
  have h1 : n / 2 ^ 8 = 0 := by omega
  have h2 : n / 2 ^ 16 = 0 := by omega
  have h3 : n / 2 ^ 24 = 0 := by omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with h | h | h | h <;> subst h <;>
    apply BitVec.eq_of_toNat_eq <;>
    simp [le32, h1, h2, h3, BitVec.extractLsb'_toNat, UInt8.toNat_ofNat] <;> omega

/-- **The string buffer after the inline copy** matches `pushString`'s. -/
theorem copyList_str (old src : List (BitVec 8)) (σstr : Array UInt8) (content : List UInt8)
    (o : Nat) (hold : ∀ i (h : i < σstr.size), old[i]? = some (σstr[i]).toBitVec)
    (hlen : content.length ≤ 32) (hroom : σstr.size + 37 ≤ old.length)
    (hsrc : ∀ j (h : j < content.length), src.getD (o + j) 0#8 = (content[j]).toBitVec) :
    ∀ i (h : i < (σstr ++ (le32 content.length ++ content ++ [0]).toArray).size),
      (copyList old src σstr.size content.length o (BitVec.ofNat 32 content.length))[i]? =
        some ((σstr ++ (le32 content.length ++ content ++ [0]).toArray)[i]).toBitVec := by
  intro i hi
  have hl4 : (le32 content.length).length = 4 := rfl
  simp only [Array.size_append, List.size_toArray, List.length_append, hl4,
    List.length_singleton] at hi
  have hcl := copyList_length old src σstr.size content.length o
    (BitVec.ofNat 32 content.length) hroom hlen
  have e : ∀ (l : List (BitVec 8)) (i : Nat) (h : i < l.length), l[i]? = some (l.getD i 0#8) := by
    intro l i h; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rw [e _ _ (by omega),
    copyList_getD old src σstr.size content.length o _ hroom hlen i (by omega)]
  congr 1
  rw [Array.getElem_append]
  split
  · rename_i h1
    have := hold i h1
    rw [e _ _ (by omega)] at this
    exact Option.some.inj this
  · rename_i h1
    rw [List.getElem_toArray]
    by_cases h2 : i < σstr.size + 4
    · rw [if_pos h2, List.getElem_append_left (by simp [hl4]; omega),
        List.getElem_append_left (by simp [hl4]; omega), le32_getElem _ _ (by omega)]
    rw [if_neg h2]
    by_cases h3 : i < σstr.size + 4 + content.length
    · rw [if_pos h3, List.getElem_append_left (by simp [hl4]; omega),
        List.getElem_append_right (by simp [hl4]; omega)]
      simp only [hl4]
      rw [hsrc _ (by omega)]
    · rw [if_neg h3, List.getElem_append_right (by simp [hl4]; omega)]
      simp

end SimdJson.Stage2
