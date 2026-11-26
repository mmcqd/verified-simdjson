import SimdJson.Exe.ParsePhase.Output

/-!
# Parse phase: the walk `.Lexe_used`, pure facts

How the tape words, tags, payloads and string lengths that `stringsEndFrom` reads on
`Stage2.tapeImage f str n` look at the machine level, and how `stringsEndFrom` unfolds.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Format SimdJson.Generated

theorem pp_tapeImage_words_size (f : Nat → BitVec 64) (str : List (BitVec 8)) (n : Nat) :
    (Stage2.tapeImage f str n).words.size = n := by
  simp [Stage2.tapeImage]

theorem pp_tapeImage_word (f : Nat → BitVec 64) (str : List (BitVec 8)) (n i : Nat) (h : i < n) :
    (Stage2.tapeImage f str n).words[i]? = some (UInt64.ofBitVec (f i)) := by
  simp [Stage2.tapeImage, h]

theorem pp_tapeImage_byte (f : Nat → BitVec 64) (str : List (BitVec 8)) (n k : Nat) :
    Tape.byte (Stage2.tapeImage f str n) k = (str[k]?).map BitVec.toNat := by
  simp only [Tape.byte, Stage2.tapeImage]
  simp [List.getElem?_map, Option.map_map]
  cases str[k]? <;> rfl

theorem pp_tag_toNat (w : BitVec 64) : (Tape.tag (UInt64.ofBitVec w)).toNat = (w >>> 56).toNat := by
  simp only [Tape.tag, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec,
    BitVec.toNat_ushiftRight]
  have := w.isLt
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have e : (56 : UInt64).toNat % 64 = 56 := rfl
  rw [e]
  omega

theorem pp_tag_beq (w : BitVec 64) (c : UInt8) :
    (Tape.tag (UInt64.ofBitVec w) == c) = (w >>> 56 == BitVec.ofNat 64 c.toNat) := by
  have h := pp_tag_toNat w
  have hc := c.toNat_lt
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro e
    apply BitVec.eq_of_toNat_eq
    rw [← h, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · intro e
    apply UInt8.toNat_inj.mp
    rw [h, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem pp_payload (w : BitVec 64) :
    Tape.payload (UInt64.ofBitVec w) = (w &&& 0xffffffffffffff#64).toNat := by
  simp only [Tape.payload, UInt64.toNat_ofBitVec, BitVec.toNat_and]
  have e : (0xffffffffffffff#64 : BitVec 64).toNat = 2 ^ 56 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod]

theorem pp_shl8_or (x y : Nat) (hy : y < 2 ^ 8) : x <<< 8 ||| y = 256 * x + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]; omega

theorem pp_pack32_toNat (a b c d : BitVec 8) :
    (pack32 a b c d).toNat = a.toNat + 2 ^ 8 * b.toNat + 2 ^ 16 * c.toNat + 2 ^ 24 * d.toNat := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  simp only [pack32, BitVec.toNat_append]
  rw [pp_shl8_or _ _ hc, pp_shl8_or _ _ hb, pp_shl8_or _ _ ha]
  omega

/-- A length that `u32At` reads is four bytes inside the buffer, and is the 32-bit word that
    `ldr w` loads there. -/
theorem pp_u32At (f : Nat → BitVec 64) (str : List (BitVec 8)) (n off len : Nat)
    (h : u32At (Stage2.tapeImage f str n) off = some len) :
    off + 4 ≤ str.length ∧ len < 2 ^ 32 ∧
    (pack32 (str.getD off 0#8) (str.getD (off + 1) 0#8) (str.getD (off + 2) 0#8)
      (str.getD (off + 3) 0#8)).zeroExtend 64 = BitVec.ofNat 64 len := by
  unfold u32At at h
  simp only [pp_tapeImage_byte] at h
  by_cases hk : off + 3 < str.length
  · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hk] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have g0 : str.getD off 0#8 = str[off] := by simp [List.getD_eq_getElem?_getD, show off < str.length by omega]
    have g1 : str.getD (off + 1) 0#8 = str[off + 1] := by
      simp [List.getD_eq_getElem?_getD, show off + 1 < str.length by omega]
    have g2 : str.getD (off + 2) 0#8 = str[off + 2] := by
      simp [List.getD_eq_getElem?_getD, show off + 2 < str.length by omega]
    have g3 : str.getD (off + 3) 0#8 = str[off + 3] := by simp [List.getD_eq_getElem?_getD, hk]
    have l0 := (str[off]'(by omega)).isLt
    have l1 := (str[off + 1]'(by omega)).isLt
    have l2 := (str[off + 2]'(by omega)).isLt
    have l3 := (str[off + 3]).isLt
    refine ⟨by omega, by omega, ?_⟩
    rw [g0, g1, g2, g3]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, pp_pack32_toNat, BitVec.toNat_ofNat, ← h]
  · exfalso
    rw [List.getElem?_eq_none (show str.length ≤ off + 3 by omega)] at h
    revert h
    cases str[off]? <;> cases str[off + 1]? <;> cases str[off + 2]? <;> simp

/-! ## Unfolding the walk -/

theorem pp_sef_stop (t : TapeImage) (stop fuel i acc : Nat) (h : stop ≤ i) :
    stringsEndFrom t stop fuel i acc = some acc := by
  cases fuel <;> simp [stringsEndFrom, h]

theorem pp_sef_zero (t : TapeImage) (stop i acc : Nat) (h : i < stop) :
    stringsEndFrom t stop 0 i acc = none := by
  simp [stringsEndFrom, show ¬ stop ≤ i by omega]

theorem pp_sef_succ (t : TapeImage) (stop fuel i acc : Nat) (w : UInt64) (h : i < stop)
    (hw : t.words[i]? = some w) :
    stringsEndFrom t stop (fuel + 1) i acc =
      if Tape.tag w == Tape.tagString then
        match u32At t (Tape.payload w) with
        | none => none
        | some len => stringsEndFrom t stop fuel (i + 1) (max acc (Tape.payload w + 4 + len + 1))
      else if Tape.tag w == Tape.tagInt || Tape.tag w == Tape.tagUInt ||
          Tape.tag w == Tape.tagDouble then
        stringsEndFrom t stop fuel (i + 2) acc
      else stringsEndFrom t stop fuel (i + 1) acc := by
  rw [stringsEndFrom, if_neg (by omega), hw]
  rfl

/-- A string word whose length the walk reads. -/
theorem pp_sef_string (t : TapeImage) (stop fuel i acc e : Nat) (w : UInt64)
    (hs : (Tape.tag w == Tape.tagString) = true)
    (h : (if Tape.tag w == Tape.tagString then
        match u32At t (Tape.payload w) with
        | none => none
        | some len => stringsEndFrom t stop fuel (i + 1) (max acc (Tape.payload w + 4 + len + 1))
      else if Tape.tag w == Tape.tagInt || Tape.tag w == Tape.tagUInt ||
          Tape.tag w == Tape.tagDouble then
        stringsEndFrom t stop fuel (i + 2) acc
      else stringsEndFrom t stop fuel (i + 1) acc) = some e) :
    ∃ len, u32At t (Tape.payload w) = some len ∧
      stringsEndFrom t stop fuel (i + 1) (max acc (Tape.payload w + 4 + len + 1)) = some e := by
  rw [if_pos hs] at h
  split at h
  · exact absurd h (by simp)
  · exact ⟨_, by assumption, h⟩

end SimdJson.Exe.ParsePhase
