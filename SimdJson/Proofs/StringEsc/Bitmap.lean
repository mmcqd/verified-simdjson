import SimdJson.Proofs.ModelCorrect.Bytes
import SimdJson.Proofs.Bidir8Asm

/-!
# The escape loop: the backslash bitmap and `firstBackslash`

Pure facts (no machine state) relating Stage 1's backslash bitmap words `bsBitmapWord input k`
to `firstBackslash (inputOf input) i`, in the forms `.Lu_find_from` and the simple-escape step
of `.Lu_seg` use them. `ctz w` is the code's `rbit` + `clz`.

The central lemma is `fb_scan`: a word `m` holding the bits of block `k`'s bitmap word at
positions `≥ j0` (and zeros below) gives the first backslash at or after `64 k + j0`: at
`64 k + ctz m` if `m ≠ 0`, else wherever it is at or after the next block.
-/

namespace SimdJson.Stage2.StringEsc

open Arm64 SimdJson.Spec SimdJson.Model.Stage2

/-- Count trailing zeros, as `rbit` then `clz` compute it. -/
abbrev ctz (x : BitVec 64) : Nat := countLeadingZeros (reverseBits x)

/-- Is there a backslash of the input at position `i`? -/
abbrev bsAt (input : ByteArray) (i : Nat) : Bool :=
  decide (i < input.size) && (byte (inputOf input) i == 0x5c)

theorem blockBsMask_foldl (bytes : Fin 64 → UInt8) (j : Nat) :
    ∀ (l : List (Fin 64)) (acc : BitVec 64),
      (l.foldl (fun (acc : BitVec 64) (i : Fin 64) =>
          if bytes i == 0x5c then acc ||| (1#64 <<< i.val) else acc) acc).getLsbD j =
        (acc.getLsbD j || l.any (fun i => decide (i.val = j) && (bytes i == 0x5c)))
  | [], acc => by simp
  | i :: l, acc => by
    rw [List.foldl_cons, blockBsMask_foldl bytes j l, List.any_cons]
    by_cases hb : (bytes i == 0x5c) = true
    · rw [if_pos hb, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
      by_cases hij : i.val = j
      · subst hij; simp [hb, i.isLt]
      · have h2 : (decide (j < 64) && !decide (j < i.val) && (1#64).getLsbD (j - i.val)) = false := by
          by_cases h : j < i.val
          · simp [h]
          · have : ¬ j - i.val = 0 := by omega
            simp [BitVec.getLsbD_one, this]
        rw [h2, Bool.or_false]
        simp [hij]
    · rw [if_neg hb]
      simp [hb]

theorem blockBsMask_getLsbD (bytes : Fin 64 → UInt8) (j : Nat) (hj : j < 64) :
    (blockBsMask bytes).getLsbD j = (bytes ⟨j, hj⟩ == 0x5c) := by
  unfold blockBsMask
  rw [blockBsMask_foldl]
  simp only [BitVec.getLsbD_zero, Bool.false_or]
  cases h : (bytes ⟨j, hj⟩ == 0x5c)
  · rw [List.any_eq_false]
    intro i _
    by_cases hij : i.val = j
    · have : i = ⟨j, hj⟩ := Fin.ext hij
      subst this; simp [h]
    · simp [hij]
  · rw [List.any_eq_true]
    exact ⟨⟨j, hj⟩, List.mem_finRange _, by simp [h]⟩

theorem byte_inputOf (input : ByteArray) (i : Nat) (hi : i < input.size) :
    input.get! i = byte (inputOf input) i := by
  have h1 : input.get! i = input.data[i]! := rfl
  have h2 : byte (inputOf input) i = input.data.getD i 0 := rfl
  have hi' : i < input.data.size := hi
  rw [h1, h2, getElem!_pos input.data i hi']
  simp [Array.getD, hi']; intro h; exact absurd hi (by omega)

/-- Bit `j` of bitmap word `k` is the backslash test at `64 k + j`. -/
theorem bsw_bit (input : ByteArray) (k j : Nat) (hj : j < 64) :
    (bsBitmapWord input k).getLsbD j = bsAt input (64 * k + j) := by
  unfold bsBitmapWord
  rw [blockBsMask_getLsbD _ j hj]
  simp only [bsAt]
  by_cases h : 64 * k + j < input.size
  · rw [dif_pos h, byte_inputOf input _ h]; simp [h]
  · rw [dif_neg h]; simp [h]

theorem fb_step' (input : ByteArray) (i : Nat) :
    firstBackslash (inputOf input) i =
      if bsAt input i then i else firstBackslash (inputOf input) (i + 1) := by
  have hsz : (inputOf input).bytes.size = input.size := rfl
  by_cases h : i < input.size
  · rw [SimdJson.Proofs.ModelCorrect.fb_step _ (by rw [hsz]; exact h)]
    simp [bsAt, h]
  · rw [SimdJson.Proofs.ModelCorrect.fb_ge_size _ (by rw [hsz]; omega),
      SimdJson.Proofs.ModelCorrect.fb_ge_size _ (by rw [hsz]; omega)]
    simp [bsAt, h]

theorem fb_ge (input : ByteArray) (i : Nat) (h : input.size ≤ i) :
    firstBackslash (inputOf input) i = input.size :=
  SimdJson.Proofs.ModelCorrect.fb_ge_size _ h

/-- `ctz` of a word whose lowest set bit is `t`. -/
theorem ctz_eq (x : BitVec 64) (t : Nat) (ht : t < 64) (hset : x.getLsbD t = true)
    (hlo : ∀ j, j < t → x.getLsbD j = false) : ctz x = t := by
  have hclz := SimdJson.Proofs.Bidir8Asm.countLeadingZeros_eq_of_msb (reverseBits x) (63 - t)
    (by omega)
    (by rw [SimdJson.Proofs.Bidir8Asm.getLsbD_reverseBits x (63 - t) (by omega),
      show 63 - (63 - t) = t by omega]; exact hset)
    (fun j hgt hj => by
      rw [SimdJson.Proofs.Bidir8Asm.getLsbD_reverseBits x j hj]
      exact hlo (63 - j) (by omega))
  simp only [ctz]; omega

/-- What `fb_scan` returns for a non-zero word: its lowest bit `t` is a backslash at
    `64 k + t`, the first one at or after `64 k + j0`, and `m` is the block's word with the bits
    below `t` cleared. -/
structure Hit (input : ByteArray) (k j0 : Nat) (m : BitVec 64) : Prop where
  le : j0 ≤ ctz m
  lt : ctz m < 64
  bs : bsAt input (64 * k + ctz m) = true
  lt_size : 64 * k + ctz m < input.size
  fb : firstBackslash (inputOf input) (64 * k + j0) = 64 * k + ctz m
  bits : ∀ j, j < 64 → m.getLsbD j = (decide (ctz m ≤ j) && (bsBitmapWord input k).getLsbD j)

theorem fb_scan_aux (input : ByteArray) (k j0 : Nat) (m : BitVec 64)
    (hm : ∀ j, j < 64 → m.getLsbD j = (decide (j0 ≤ j) && (bsBitmapWord input k).getLsbD j)) :
    ∀ n j, j + n = 64 → j0 ≤ j → (∀ t, t < j → m.getLsbD t = false) →
      (m ≠ 0 → Hit input k j0 m ∧
        firstBackslash (inputOf input) (64 * k + j) = 64 * k + ctz m) ∧
      (m = 0 → firstBackslash (inputOf input) (64 * k + j) =
        firstBackslash (inputOf input) (64 * k + 64))
  | 0, j, hn, _, hlo => by
    have hj : j = 64 := by omega
    subst hj
    have hm0 : m = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro t ht; rw [hlo t ht]; simp
    exact ⟨fun h => absurd hm0 h, fun _ => rfl⟩
  | n + 1, j, hn, hj0, hlo => by
    have hj : j < 64 := by omega
    by_cases hb : bsAt input (64 * k + j) = true
    · have hmj : m.getLsbD j = true := by rw [hm j hj, bsw_bit input k j hj, hb]; simp [hj0]
      have hne : m ≠ 0 := by
        intro h; rw [h] at hmj; simp at hmj
      have hct : ctz m = j := ctz_eq m j hj hmj hlo
      have hfb : firstBackslash (inputOf input) (64 * k + j) = 64 * k + j := by
        rw [fb_step' input, if_pos hb]
      refine ⟨fun _ => ⟨?_, hfb.trans (by rw [hct])⟩, fun h => absurd h hne⟩
      have hfb0 : firstBackslash (inputOf input) (64 * k + j0) = 64 * k + j := by
        rw [← hfb]
        -- no backslash in `[64 k + j0, 64 k + j)`
        have key : ∀ d, d ≤ j - j0 → firstBackslash (inputOf input) (64 * k + (j - d)) =
            firstBackslash (inputOf input) (64 * k + j) := by
          intro d
          induction d with
          | zero => intro _; rfl
          | succ d ih =>
            intro hd
            have ht : j - (d + 1) < j := by omega
            have hb' : bsAt input (64 * k + (j - (d + 1))) = false := by
              have := hlo (j - (d + 1)) ht
              rw [hm _ (by omega), bsw_bit input k _ (by omega)] at this
              simpa [show j0 ≤ j - (d + 1) by omega] using this
            rw [fb_step' input, if_neg (by simp [hb']),
              show 64 * k + (j - (d + 1)) + 1 = 64 * k + (j - d) by omega]
            exact ih (by omega)
        have := key (j - j0) (Nat.le_refl _)
        rwa [show j - (j - j0) = j0 by omega] at this
      have hsz : 64 * k + j < input.size := by
        simp only [bsAt, Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.1
      refine ⟨by omega, by omega, by rw [hct]; exact hb, by rw [hct]; exact hsz,
        by rw [hct]; exact hfb0, ?_⟩
      intro t ht
      rw [hct, hm t ht]
      by_cases htj : j ≤ t
      · simp [htj, show j0 ≤ t by omega]
      · have := hlo t (by omega)
        rw [hm t ht] at this
        rw [this]; simp [htj]
    · have hb' : bsAt input (64 * k + j) = false := by simpa using hb
      have hmj : m.getLsbD j = false := by rw [hm j hj, bsw_bit input k j hj, hb']; simp
      have ih := fb_scan_aux input k j0 m hm n (j + 1) (by omega) (by omega)
        (fun t ht => by
          by_cases htj : t = j
          · rw [htj]; exact hmj
          · exact hlo t (by omega))
      have hstep : firstBackslash (inputOf input) (64 * k + j) =
          firstBackslash (inputOf input) (64 * k + (j + 1)) := by
        rw [fb_step' input, if_neg (by simp [hb'])]; rfl
      rw [hstep]
      exact ih

/-- **The bitmap scan.** `m` holds the bits of block `k`'s bitmap word at positions `≥ j0`. -/
theorem fb_scan (input : ByteArray) (k j0 : Nat) (hj0 : j0 ≤ 64) (m : BitVec 64)
    (hm : ∀ j, j < 64 → m.getLsbD j = (decide (j0 ≤ j) && (bsBitmapWord input k).getLsbD j)) :
    (m ≠ 0 → Hit input k j0 m) ∧
    (m = 0 → firstBackslash (inputOf input) (64 * k + j0) =
      firstBackslash (inputOf input) (64 * k + 64)) := by
  have h := fb_scan_aux input k j0 m hm (64 - j0) j0 (by omega) (Nat.le_refl _)
    (fun t ht => by rw [hm t (by omega)]; simp [show ¬ j0 ≤ t by omega])
  exact ⟨fun hne => (h.1 hne).1, h.2⟩


/-- `.Lu_find_from`, first word: the word of `i` with the bits below `i % 64` masked off
    (`lsl x8, #-1, x10; ands x15, x15, x8`). -/
theorem fb_masked (input : ByteArray) (i : Nat) :
    let m := bsBitmapWord input (i / 64) &&& (BitVec.allOnes 64 <<< (i % 64))
    (m ≠ 0 → Hit input (i / 64) (i % 64) m) ∧
    (m = 0 → firstBackslash (inputOf input) i =
      firstBackslash (inputOf input) (64 * (i / 64 + 1))) := by
  intro m
  have h := fb_scan input (i / 64) (i % 64) (by omega) m (fun j hj => by
    simp only [m, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
    by_cases h : i % 64 ≤ j
    · simp [h, hj, show ¬ j < i % 64 by omega]; intro; omega
    · simp [h, show j < i % 64 by omega])
  refine ⟨h.1, fun h0 => ?_⟩
  have := h.2 h0
  rw [show 64 * (i / 64) + i % 64 = i by omega] at this
  rw [this]; congr 1

/-- `.Lu_find_from`, a whole word (the next word, or a word of the scan loop). -/
theorem fb_word (input : ByteArray) (k : Nat) :
    let m := bsBitmapWord input k
    (m ≠ 0 → Hit input k 0 m) ∧
    (m = 0 → firstBackslash (inputOf input) (64 * k) =
      firstBackslash (inputOf input) (64 * (k + 1))) := by
  intro m
  have h := fb_scan input k 0 (by omega) m (fun j _ => by simp [m])
  refine ⟨h.1, fun h0 => ?_⟩
  have := h.2 h0
  rw [Nat.add_zero] at this
  rw [this]; congr 1

theorem three_shl_bit (s j : Nat) (hs : s < 64) (hj : j < 64) :
    (3#64 <<< s).getLsbD j = (decide (s ≤ j) && decide (j < s + 2)) := by
  rw [BitVec.getLsbD_shiftLeft]
  have h3 : ∀ t, t < 64 → (3#64).getLsbD t = decide (t < 2) := by decide
  by_cases h : j < s
  · simp [h, show ¬ s ≤ j by omega]
  · rw [h3 (j - s) (by omega)]
    simp [h, hj, show s ≤ j by omega]
    omega

/-- **Simple escape** at the backslash `b` (`bics x9, x9, 3 << (b % 64)`): with `x9` the word of
    `b`'s block with the bits below `b % 64` cleared, a non-zero result gives the first backslash
    at or after `b + 2` within the same word. -/
theorem fb_bics (input : ByteArray) (b : Nat) (x9 : BitVec 64)
    (hx9 : ∀ j, j < 64 → x9.getLsbD j =
      (decide (b % 64 ≤ j) && (bsBitmapWord input (b / 64)).getLsbD j))
    (hne : x9 &&& ~~~(3#64 <<< (b % 64)) ≠ 0) :
    Hit input (b / 64) (b % 64 + 2) (x9 &&& ~~~(3#64 <<< (b % 64))) ∧
    firstBackslash (inputOf input) (b + 2) =
      64 * (b / 64) + ctz (x9 &&& ~~~(3#64 <<< (b % 64))) := by
  have hbits : ∀ j, j < 64 → (x9 &&& ~~~(3#64 <<< (b % 64))).getLsbD j =
      (decide (b % 64 + 2 ≤ j) && (bsBitmapWord input (b / 64)).getLsbD j) := by
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, three_shl_bit _ _ (by omega) hj, hx9 j hj]
    by_cases h1 : b % 64 + 2 ≤ j
    · simp [h1, hj, show b % 64 ≤ j by omega, show ¬ j < b % 64 + 2 by omega]
    · by_cases h2 : b % 64 ≤ j
      · simp [h1, h2, hj, show j < b % 64 + 2 by omega]
      · simp [h1, h2]
  by_cases h63 : b % 64 + 2 ≤ 64
  · have h := (fb_scan input (b / 64) (b % 64 + 2) h63 _ hbits).1 hne
    refine ⟨h, ?_⟩
    have := h.fb
    rwa [show 64 * (b / 64) + (b % 64 + 2) = b + 2 by omega] at this
  · exfalso; apply hne
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [hbits j hj]; simp [show ¬ b % 64 + 2 ≤ j by omega]

/-- No word at or after `size`: the first backslash is the end. -/
theorem fb_end (input : ByteArray) (k : Nat) (hk : input.size ≤ 64 * k) :
    firstBackslash (inputOf input) (64 * k) = input.size := fb_ge input _ hk

end SimdJson.Stage2.StringEsc
