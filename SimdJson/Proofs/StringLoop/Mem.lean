import SimdJson.Proofs.StringSlow.Mem

/-!
# The escape loop: what the string buffer holds

`sl_Mem` is the loop invariant on the memory contents: the model's string buffer `σstr` as a
prefix, the decoded bytes `out` from `σstr.size + 4`, and the other `Data` fields fixed.
`sl_Ext D D' dst enc` says a stretch wrote `enc` at `dst` and changed nothing below it.
-/

namespace SimdJson.Stage2

open ProofLib

structure sl_Mem (c : Call) (σstr : Array UInt8) (out : List UInt8) (T0 : Nat → BitVec 64)
    (sp0 sp1 : BitVec 64) (D : Data) : Prop where
  sized : D.WellSized c
  tape : D.tape = T0
  spill0 : D.spill 0 = sp0
  spill1 : D.spill 1 = sp1
  pre : ∀ j (h : j < σstr.size), D.str.getD j 0#8 = (σstr[j]).toBitVec
  out : ∀ t (h : t < out.length), D.str.getD (σstr.size + 4 + t) 0#8 = (out[t]).toBitVec

def sl_Ext (D D' : Data) (dst : Nat) (enc : List UInt8) : Prop :=
  D'.str.length = D.str.length ∧ (∀ k, k < dst → D'.str.getD k 0#8 = D.str.getD k 0#8) ∧
  (∀ t (h : t < enc.length), D'.str.getD (dst + t) 0#8 = (enc[t]).toBitVec) ∧
  D'.tape = D.tape ∧ D'.spill = D.spill ∧ D'.low = D.low ∧ D'.gapA = D.gapA ∧ D'.gapB = D.gapB

theorem sl_mem_ext {c : Call} {σstr : Array UInt8} {out enc : List UInt8} {T0 : Nat → BitVec 64}
    {sp0 sp1 : BitVec 64} {D D' : Data} (hm : sl_Mem c σstr out T0 sp0 sp1 D)
    (he : sl_Ext D D' (σstr.size + 4 + out.length) enc) : sl_Mem c σstr (out ++ enc) T0 sp0 sp1 D' := by
  obtain ⟨hl, hlo, hnew, ht, hs, h1, h2, h3⟩ := he
  refine ⟨⟨by rw [hl]; exact hm.sized.str, by rw [h1]; exact hm.sized.low, by rw [h2]; exact hm.sized.gapA,
    by rw [h3]; exact hm.sized.gapB⟩, by rw [ht]; exact hm.tape, by rw [hs]; exact hm.spill0,
    by rw [hs]; exact hm.spill1, fun j hj => by rw [hlo j (by omega)]; exact hm.pre j hj, ?_⟩
  intro t ht'
  by_cases h : t < out.length
  · rw [hlo _ (by omega), List.getElem_append_left h]; exact hm.out t h
  · have := hnew (t - out.length) (by simp at ht'; omega)
    rw [show σstr.size + 4 + out.length + (t - out.length) = σstr.size + 4 + t by omega] at this
    rw [this, List.getElem_append_right (by omega)]

theorem sl_ext_write8 (D : Data) (dst : Nat) (u : UInt8) (v : BitVec 8) (hv : v = u.toBitVec)
    (hd : dst < D.str.length) :
    sl_Ext D { D with str := ByteSlice.write8 D.str dst v } dst [u] := by
  refine ⟨ByteSlice.write8_length _ _ _ (by omega), fun k hk => ?_, fun t ht => ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  · simp only; rw [ByteSlice.getD_write8 _ _ _ _ _ (by omega), if_neg (by omega)]
  · simp at ht; subst ht
    simp only; rw [ByteSlice.getD_write8 _ _ _ _ _ (by omega), if_pos (by omega), hv]; rfl

theorem sl_ext_write8x2 (D : Data) (dst : Nat) (u0 u1 : UInt8) (v0 v1 : BitVec 8)
    (h0 : v0 = u0.toBitVec) (h1 : v1 = u1.toBitVec) (hd : dst + 2 ≤ D.str.length) :
    sl_Ext D { D with str := ByteSlice.write8 (ByteSlice.write8 D.str dst v0) (dst + 1) v1 } dst [u0, u1] := by
  have hl1 := ByteSlice.write8_length D.str dst v0 (by omega)
  refine ⟨by rw [ByteSlice.write8_length _ _ _ (by omega), hl1], fun k hk => ?_, fun t ht => ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  · simp only; rw [ByteSlice.getD_write8 _ _ _ _ _ (by omega), if_neg (by omega),
      ByteSlice.getD_write8 _ _ _ _ _ (by omega), if_neg (by omega)]
  · simp at ht
    simp only; rw [ByteSlice.getD_write8 _ _ _ _ _ (by omega), ByteSlice.getD_write8 _ _ _ _ _ (by omega)]
    rcases (show t = 0 ∨ t = 1 by omega) with h | h <;> subst h
    · rw [if_neg (by omega), if_pos (by omega), h0]; rfl
    · rw [if_pos (by omega), h1]; rfl

theorem sl_ext_write32 (D : Data) (dst : Nat) (enc : List UInt8) (v : BitVec 32)
    (henc : ∀ t (h : t < enc.length), (enc[t]).toBitVec = v.extractLsb' (8 * t) 8) (hle : enc.length ≤ 4)
    (hd : dst + 4 ≤ D.str.length) :
    sl_Ext D { D with str := ByteSlice.write32 D.str dst v } dst enc := by
  refine ⟨ByteSlice.write32_length _ _ _ (by omega), fun k hk => ?_, fun t ht => ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  · simp only; rw [ByteSlice.getD_write32 _ _ _ _ _ (by omega), if_neg (by omega)]
  · simp only; rw [ByteSlice.getD_write32 _ _ _ _ _ (by omega), if_pos (by omega), henc t ht]
    congr 2; omega

theorem sl_ext_blit (D : Data) (src : List (BitVec 8)) (dst so L : Nat) (seg : List UInt8)
    (hseg : ∀ t (h : t < seg.length), (seg[t]).toBitVec = src.getD (so + t) 0#8) (hle : seg.length ≤ L)
    (hd : dst + L ≤ D.str.length) :
    sl_Ext D { D with str := blit D.str src dst so L } dst seg := by
  refine ⟨blit_length _ _ _ _ _, fun k hk => ?_, fun t ht => ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only
    by_cases hk' : k < D.str.length
    · rw [getD_blit _ _ _ _ _ _ hk', if_neg (by omega)]
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        rw [blit_length]; omega), List.getElem?_eq_none (by omega)]
  · simp only
    by_cases hk' : dst + t < D.str.length
    · rw [getD_blit _ _ _ _ _ _ hk', if_pos (by omega), hseg t ht]; congr 2; omega
    · omega

end SimdJson.Stage2
