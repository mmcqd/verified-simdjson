import SimdJson.Proofs.Stage1LoopDefs
import SimdJson.Proofs.TailCopyAsm

/-!
# From the Main-Loop Invariant to the Final Specification

Pure (machine-independent) lemmas that turn the loop invariant of `_simdjson_stage1_lut`
after `numBlocks input` iterations into the final specification: the bytes consumed are the
input followed by spaces, the UTF-8 verdict is `isValidUtf8 input`, the value returned in `x0`
is `stage1Ret input`, and the output array holds `(stage1IndexGlobal input).indices`.
-/

namespace SimdJson.Proofs.Stage1Final

open SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.Stage1AAsm (encInStr)
open SimdJson.Proofs.Utf8Asm (Utf8Inv utf8Inv_final)
open SimdJson.Proofs.TailCopyAsm (stage1Result stage1Result_utf8_err stage1Result_unclosed
  stage1Result_count)

/-! ## The consumed bytes -/

theorem blocksList_succ (input : ByteArray) (n : Nat) :
    blocksList input (n + 1) = blocksList input n ++ List.ofFn (blockBytes input n) := rfl

theorem blocksList_length (input : ByteArray) (n : Nat) :
    (blocksList input n).length = 64 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocksList_succ, List.length_append, ih, List.length_ofFn]
    omega

/-- The first `n` blocks are the first `64 * n` bytes of the space-padded input. -/
theorem blocksList_eq_map (input : ByteArray) (n : Nat) :
    blocksList input n = (List.range (64 * n)).map (paddedGet input) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hblk : List.ofFn (blockBytes input n) =
        ((List.range 64).map (64 * n + ·)).map (paddedGet input) := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_map, List.length_map, List.length_range]
      · intro i h1 h2
        rw [List.getElem_ofFn, List.getElem_map, List.getElem_map, List.getElem_range]
        rfl
    rw [blocksList_succ, ih, hblk, show 64 * (n + 1) = 64 * n + 64 by omega, List.range_add,
      List.map_append]

theorem le_numBlocks (input : ByteArray) : input.size ≤ 64 * numBlocks input := by
  unfold numBlocks
  omega

theorem blocksList_numBlocks (input : ByteArray) :
    blocksList input (numBlocks input) =
      input.data.toList ++ List.replicate (64 * numBlocks input - input.size) (0x20 : UInt8) := by
  have hm := le_numBlocks input
  have hsz : input.data.toList.length = input.size := by
    rw [Array.length_toList]
    rfl
  rw [blocksList_eq_map]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_append, List.length_replicate, hsz]
    omega
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    by_cases hi : i < input.size
    · rw [List.getElem_append_left (by omega)]
      simp [paddedGet, hi, ByteArray.get!]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      simp [paddedGet, hi]

theorem klRun_blocksList (input : ByteArray) :
    klRun (blocksList input (numBlocks input)) = isValidUtf8 input := by
  rw [blocksList_numBlocks, klRun_append_spaces, klRun_iff_isValidUtf8]

/-! ## The emitted indices -/

theorem stage1Blocks_length_succ (input : ByteArray) (n : Nat) :
    (stage1Blocks input (n + 1)).1.length =
      (stage1Blocks input n).1.length +
        (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).length := by
  have hsucc : stage1Blocks input (n + 1) =
      ((stage1Blocks input n).1 ++
          (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).map
            (64 * n + ·),
        (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2) := rfl
  rw [hsucc, List.length_append, List.length_map]

/-- The number of indices emitted is monotone in the number of blocks processed. -/
theorem stage1Blocks_length_mono (input : ByteArray) {n m : Nat} (h : n ≤ m) :
    (stage1Blocks input n).1.length ≤ (stage1Blocks input m).1.length := by
  rw [stage1Blocks_eq_scan, stage1Blocks_eq_scan]
  dsimp only
  rw [show 64 * m = 64 * n + (64 * m - 64 * n) by omega, List.range_add, List.filter_append,
    List.length_append]
  omega

theorem stage1Blocks_length_le (input : ByteArray) (n : Nat) (hn : n ≤ numBlocks input) :
    (stage1Blocks input n).1.length ≤ input.size := by
  refine Nat.le_trans (stage1Blocks_length_mono input hn) ?_
  rw [stage1Blocks_eq_scan]
  dsimp only
  rw [filter_emitAt_padded _ _ (le_numBlocks input)]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem stage1Blocks_final (input : ByteArray) :
    (stage1Blocks input (numBlocks input)).1 = (stage1IndexGlobal input).indices.toList ∧
    (stage1Blocks input (numBlocks input)).2.inString =
      (stage1IndexGlobal input).unclosedString := by
  rw [stage1IndexGlobal_eq_blocks]
  exact ⟨rfl, rfl⟩

/-! ## The return value -/

private theorem count_bv (out : BitVec 64) (k : Nat) (hk : k < 2 ^ 32) :
    (out + BitVec.ofNat 64 (4 * k) - out) >>> 2 = BitVec.ofNat 64 k := by
  have h1 : out + BitVec.ofNat 64 (4 * k) - out = BitVec.ofNat 64 (4 * k) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem stage1Result_eq_stage1Ret (input : ByteArray) (out : BitVec 64)
    (v12 v13 : BitVec 128) (x24 x22 x2 x19 : BitVec 64)
    (hsize : input.size < 2 ^ 32)
    (hutf : Utf8Inv (blocksList input (numBlocks input)) v12 v13 x24)
    (h22 : x22 = encInStr (stage1Blocks input (numBlocks input)).2.inString)
    (h2 : x2 = out + BitVec.ofNat 64 (4 * (stage1Blocks input (numBlocks input)).1.length))
    (h19 : x19 = out) :
    stage1Result v12 x24 x22 x2 x19 = stage1Ret input := by
  have hfin := utf8Inv_final hutf
  rw [klRun_blocksList] at hfin
  obtain ⟨hidx, hstr⟩ := stage1Blocks_final input
  have hlen : (stage1Blocks input (numBlocks input)).1.length =
      (stage1IndexGlobal input).indices.size := by
    rw [hidx, Array.length_toList]
  have hle := stage1Blocks_length_le input (numBlocks input) (Nat.le_refl _)
  rw [hstr] at h22
  rw [hlen] at h2 hle
  unfold stage1Ret
  by_cases hv : isValidUtf8 input = false
  · simp only [hv, ↓reduceIte]
    exact stage1Result_utf8_err x22 x2 x19 (hfin.mpr hv)
  · simp only [hv]
    have hgood : ¬ (v12 ≠ 0#128 ∨ x24 ≠ 0#64) := fun h => hv (hfin.mp h)
    have hv12 : v12 = 0#128 := Classical.byContradiction fun h => hgood (Or.inl h)
    have hx24 : x24 = 0#64 := Classical.byContradiction fun h => hgood (Or.inr h)
    by_cases hu : (stage1IndexGlobal input).unclosedString = true
    · simp only [hu, ↓reduceIte]
      have hne : x22 ≠ 0#64 := by
        rw [h22, hu]
        decide
      exact stage1Result_unclosed x2 x19 hv12 hx24 hne
    · simp only [hu]
      have hz : x22 = 0#64 := by
        rw [h22, Bool.eq_false_iff.mpr hu]
        rfl
      rw [stage1Result_count x2 x19 hv12 hx24 hz, h2, h19]
      exact count_bv out _ (by omega)

/-! ## The output array -/

private theorem written_aux (arr : Nat → BitVec 32) (l : List Nat) (a : Array Nat)
    (ha : l = a.toList)
    (h : ∀ j (hj : j < l.length), arr j = BitVec.ofNat 32 (l[j])) :
    ∀ j (hj : j < a.size), arr j = BitVec.ofNat 32 (a[j]) := by
  subst ha
  intro j hj
  rw [h j (by rw [Array.length_toList]; exact hj), Array.getElem_toList]

theorem written_eq_indices (input : ByteArray) (arr : Nat → BitVec 32)
    (h : ∀ j (hj : j < (stage1Blocks input (numBlocks input)).1.length),
      arr j = BitVec.ofNat 32 ((stage1Blocks input (numBlocks input)).1[j])) :
    ∀ j (hj : j < (stage1IndexGlobal input).indices.size),
      arr j = BitVec.ofNat 32 ((stage1IndexGlobal input).indices[j]) :=
  written_aux arr _ _ (stage1Blocks_final input).1 h

end SimdJson.Proofs.Stage1Final
