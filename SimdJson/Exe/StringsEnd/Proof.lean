import SimdJson.Exe.TapeSize.Basic
import SimdJson.Exe.StringsEnd

/-!
# Only the strings in use matter: proof of `StringsEndStatement`

`se_main` is one induction on the decoder's fuel, over `decodeValue`, `decodeElements` and
`decodeMembers` together: for every entry the decoder reads, the flat walk `stringsEndFrom`
crosses the same words (in at most as many steps as there are words), the largest string end
`a` it meets is inside the buffer, and the decoder gives the same answer on the image whose
string buffer is cut at any `e ≥ a`.
-/

namespace SimdJson.Exe.StringsEnd

open SimdJson.Format SimdJson.Format.Tape
open SimdJson.Proofs.ModelCorrect (tag_word tag_word0 tlen tlenE tlenM)
open SimdJson.Exe.TapeSize (decode_len)

/-- The image with its string buffer cut at `e`. -/
def cut (t : TapeImage) (e : Nat) : TapeImage := { t with strbuf := t.strbuf.extract 0 e }

theorem cut_words (t : TapeImage) (e : Nat) : (cut t e).words = t.words := rfl

theorem cut_data (t : TapeImage) (e : Nat) :
    (cut t e).strbuf.data = t.strbuf.data.extract 0 e := by
  simp only [cut, ByteArray.data_extract]

theorem byte_cut {t : TapeImage} {e k : Nat} (h : k < e) : byte (cut t e) k = byte t k := by
  unfold byte
  rw [cut_data, Array.getElem?_extract]
  split
  · simp
  · rename_i h'
    rw [Array.getElem?_eq_none (by omega)]

theorem byte_lt {t : TapeImage} {k b : Nat} (h : byte t k = some b) : k < t.strbuf.size := by
  unfold byte at h
  rcases Nat.lt_or_ge k t.strbuf.data.size with h' | h'
  · exact h'
  · rw [Array.getElem?_eq_none h'] at h; cases h

theorem lt_of_get {a : Array UInt64} {i : Nat} {x : UInt64} (h : a[i]? = some x) : i < a.size := by
  rcases Nat.lt_or_ge i a.size with h' | h'
  · exact h'
  · rw [Array.getElem?_eq_none h'] at h; cases h

theorem matchingClose_cut (t : TapeImage) (e i : Nat) (w : UInt64) (c : UInt8) :
    matchingClose (cut t e) i w c = matchingClose t i w c := rfl

/-- What a decoded string entry gives: its word, its length as the walk reads it, its end
    inside the buffer, and the same decoding on any cut at or after its end. -/
theorem se_string {t : TapeImage} {i : Nat} {s : List UInt8} (h : decodeString t i = some s) :
    ∃ w len, t.words[i]? = some w ∧ (tag w == tagString) = true ∧
      u32At t (payload w) = some len ∧ payload w + 4 + len + 1 ≤ t.strbuf.size ∧
      ∀ e, payload w + 4 + len + 1 ≤ e → decodeString (cut t e) i = some s := by
  unfold decodeString at h
  cases hw : t.words[i]? with
  | none => simp [hw] at h
  | some w =>
    simp only [hw] at h
    split at h
    · cases h
    rename_i hne
    have ht : (tag w == tagString) = true := by simpa using hne
    split at h
    · rename_i b0 b1 b2 b3 h0 h1 h2 h3
      split at h
      · rename_i hz
        have hz' : byte t (payload w + 4 + (b0 + 2 ^ 8 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3)) =
            some 0 := by simpa using hz
        have hlt := byte_lt hz'
        refine ⟨w, b0 + 2 ^ 8 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3, rfl, ht, ?_, ?_, ?_⟩
        · simp only [u32At, h0, h1, h2, h3]
        · simp only [ByteArray.size] at hlt ⊢; omega
        · intro e he
          unfold decodeString
          rw [cut_words, hw]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          simp (disch := omega) only [byte_cut]
          simp only [h0, h1, h2, h3]
          simp (disch := omega) only [byte_cut]
          simp only [hz', BEq.rfl, ↓reduceIte]
          rw [← h, cut_data, Array.extract_extract]
          congr 3
          · omega
          · omega
      · cases h
    · cases h

/-! ## Steps of the walk -/

theorem walk_stop {t : TapeImage} {stop i : Nat} (h : stop ≤ i) (F acc : Nat) :
    stringsEndFrom t stop F i acc = some acc := by
  cases F with
  | zero => simp [stringsEndFrom, h]
  | succ F => simp [stringsEndFrom, h]

theorem walk_str {t : TapeImage} {stop i : Nat} {w : UInt64} {len : Nat} (hi : i < stop)
    (hw : t.words[i]? = some w) (ht : (tag w == tagString) = true)
    (hu : u32At t (payload w) = some len) (F acc : Nat) :
    stringsEndFrom t stop (F + 1) i acc =
      stringsEndFrom t stop F (i + 1) (max acc (payload w + 4 + len + 1)) := by
  rw [stringsEndFrom, if_neg (by omega), hw]
  simp only [ht, ↓reduceIte, hu]

theorem walk_one {t : TapeImage} {stop i : Nat} {w : UInt64} (hi : i < stop)
    (hw : t.words[i]? = some w) (hs : ¬ (tag w == tagString) = true)
    (hn : ¬ (tag w == tagInt || tag w == tagUInt || tag w == tagDouble) = true) (F acc : Nat) :
    stringsEndFrom t stop (F + 1) i acc = stringsEndFrom t stop F (i + 1) acc := by
  rw [stringsEndFrom, if_neg (by omega), hw]
  simp only [hs, hn, Bool.false_eq_true, ↓reduceIte]

theorem walk_two {t : TapeImage} {stop i : Nat} {w : UInt64} (hi : i < stop)
    (hw : t.words[i]? = some w) (hs : ¬ (tag w == tagString) = true)
    (hn : (tag w == tagInt || tag w == tagUInt || tag w == tagDouble) = true) (F acc : Nat) :
    stringsEndFrom t stop (F + 1) i acc = stringsEndFrom t stop F (i + 2) acc := by
  rw [stringsEndFrom, if_neg (by omega), hw]
  simp only [hs, hn, Bool.false_eq_true, ↓reduceIte]

theorem num_tag {w x : UInt64} {n : DomNumber} (h : decodeNumber w x = some n) :
    (tag w == tagInt || tag w == tagUInt || tag w == tagDouble) = true := by
  unfold decodeNumber at h
  split at h
  · rename_i hh; rw [eq_of_beq hh, tag_word0]; decide
  split at h
  · rename_i hh; rw [eq_of_beq hh, tag_word0]; decide
  split at h
  · rename_i hh; rw [eq_of_beq hh, tag_word0]; decide
  cases h

/-! ## The induction -/

theorem se_main (t : TapeImage) (stop : Nat) (hn : t.words.size < 2 ^ 56) : ∀ fuel : Nat,
    (∀ i v next, decodeValue t fuel i = some (v, next) → next ≤ stop →
      ∃ a k, k ≤ next - i ∧ a ≤ t.strbuf.size ∧
        (∀ F acc, stringsEndFrom t stop (F + k) i acc =
          stringsEndFrom t stop F next (max acc a)) ∧
        ∀ e, a ≤ e → decodeValue (cut t e) fuel i = some (v, next)) ∧
    (∀ i close vs, decodeElements t fuel i close = some vs → close ≤ stop →
      ∃ a k, k ≤ close - i ∧ a ≤ t.strbuf.size ∧
        (∀ F acc, stringsEndFrom t stop (F + k) i acc =
          stringsEndFrom t stop F close (max acc a)) ∧
        ∀ e, a ≤ e → decodeElements (cut t e) fuel i close = some vs) ∧
    (∀ i close ms, decodeMembers t fuel i close = some ms → close ≤ stop →
      ∃ a k, k ≤ close - i ∧ a ≤ t.strbuf.size ∧
        (∀ F acc, stringsEndFrom t stop (F + k) i acc =
          stringsEndFrom t stop F close (max acc a)) ∧
        ∀ e, a ≤ e → decodeMembers (cut t e) fuel i close = some ms) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun i v next h => ?_, fun i close vs h => ?_, fun i close ms h => ?_⟩ <;>
      simp [decodeValue, decodeElements, decodeMembers] at h
  | succ f ih =>
    obtain ⟨ihV, ihE, ihM⟩ := ih
    refine ⟨fun i v next h hstop => ?_, fun i close vs h hstop => ?_,
      fun i close ms h hstop => ?_⟩
    · have h0 := h
      rw [decodeValue] at h
      cases hw : t.words[i]? with
      | none => simp [hw] at h
      | some w =>
        simp only [hw] at h
        have hiw := lt_of_get hw
        by_cases h1 : (tag w == tagArrayOpen) = true
        · rw [if_pos h1] at h
          have htw : tag w = tagArrayOpen := eq_of_beq h1
          cases hm : matchingClose t i w tagArrayClose with
          | none => simp [hm] at h
          | some cc =>
            obtain ⟨cl, count⟩ := cc
            simp only [hm] at h
            have hm' := hm
            simp only [matchingClose] at hm'
            split at hm'
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hm'
              obtain ⟨rfl, -⟩ := hm'
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              obtain ⟨hicl, hcl⟩ := hc
              have hclw := lt_of_get hcl
              cases he : decodeElements t f (i + 1) (payload w % 2 ^ 32 - 1) with
              | none => simp [he] at h
              | some vs =>
                simp only [he] at h
                split at h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨a, k, hk, ha, hwalk, hcut⟩ := ihE _ _ _ he (by omega)
                  refine ⟨a, k + 2, by omega, ha, fun F acc => ?_, fun e hae => ?_⟩
                  · rw [show F + (k + 2) = (F + 1 + k) + 1 by omega,
                      walk_one (by omega) hw (by rw [htw]; decide) (by rw [htw]; decide),
                      hwalk, walk_one (by omega) hcl (by rw [tag_word _ (by omega)]; decide)
                        (by rw [tag_word _ (by omega)]; decide)]
                  · rw [← h0, decodeValue, decodeValue, cut_words, hw]
                    simp only [if_pos h1, matchingClose_cut, hm, he, hcut e hae]
                · simp at h
            · cases hm'
        rw [if_neg h1] at h
        by_cases h2 : (tag w == tagObjectOpen) = true
        · rw [if_pos h2] at h
          have htw : tag w = tagObjectOpen := eq_of_beq h2
          cases hm : matchingClose t i w tagObjectClose with
          | none => simp [hm] at h
          | some cc =>
            obtain ⟨cl, count⟩ := cc
            simp only [hm] at h
            have hm' := hm
            simp only [matchingClose] at hm'
            split at hm'
            · rename_i hc
              simp only [Option.some.injEq, Prod.mk.injEq] at hm'
              obtain ⟨rfl, -⟩ := hm'
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              obtain ⟨hicl, hcl⟩ := hc
              have hclw := lt_of_get hcl
              cases he : decodeMembers t f (i + 1) (payload w % 2 ^ 32 - 1) with
              | none => simp [he] at h
              | some ms =>
                simp only [he] at h
                split at h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨a, k, hk, ha, hwalk, hcut⟩ := ihM _ _ _ he (by omega)
                  refine ⟨a, k + 2, by omega, ha, fun F acc => ?_, fun e hae => ?_⟩
                  · rw [show F + (k + 2) = (F + 1 + k) + 1 by omega,
                      walk_one (by omega) hw (by rw [htw]; decide) (by rw [htw]; decide),
                      hwalk, walk_one (by omega) hcl (by rw [tag_word _ (by omega)]; decide)
                        (by rw [tag_word _ (by omega)]; decide)]
                  · rw [← h0, decodeValue, decodeValue, cut_words, hw]
                    simp only [if_neg h1, if_pos h2, matchingClose_cut, hm, he, hcut e hae]
                · simp at h
            · cases hm'
        rw [if_neg h2] at h
        by_cases h3 : (tag w == tagString) = true
        · rw [if_pos h3] at h
          cases hs : decodeString t i with
          | none => simp [hs] at h
          | some s =>
            simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨w', len, hw', ht', hu, hlt, hcut⟩ := se_string hs
            rw [hw] at hw'
            cases hw'
            refine ⟨payload w + 4 + len + 1, 1, by omega, hlt, fun F acc => ?_, fun e hae => ?_⟩
            · exact walk_str (by omega) hw ht' hu F acc
            · rw [decodeValue, cut_words, hw]
              simp only [if_neg h1, if_neg h2, if_pos h3, hcut e hae, Option.map_some]
        rw [if_neg h3] at h
        have hnot : ∀ c : UInt8, w = word c 0 →
            ¬ (tag w == tagInt || tag w == tagUInt || tag w == tagDouble) = true →
            next = i + 1 →
            ∃ a k, k ≤ next - i ∧ a ≤ t.strbuf.size ∧
              (∀ F acc, stringsEndFrom t stop (F + k) i acc =
                stringsEndFrom t stop F next (max acc a)) ∧
              ∀ e, a ≤ e → decodeValue (cut t e) (f + 1) i = some (v, next) := by
          intro c _ hnum hnx
          subst hnx
          refine ⟨0, 1, by omega, Nat.zero_le _, fun F acc => ?_, fun e _ => ?_⟩
          · rw [walk_one (by omega) hw h3 hnum, Nat.max_zero]
          · rw [← h0, decodeValue, decodeValue, cut_words, hw]
            simp only [if_neg h1, if_neg h2, if_neg h3]
        split at h
        · rename_i h4
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hnot tagTrue (eq_of_beq h4) (by rw [eq_of_beq h4, tag_word0]; decide) rfl
        split at h
        · rename_i h5
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hnot tagFalse (eq_of_beq h5) (by rw [eq_of_beq h5, tag_word0]; decide) rfl
        split at h
        · rename_i h6
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hnot tagNull (eq_of_beq h6) (by rw [eq_of_beq h6, tag_word0]; decide) rfl
        cases hv : t.words[i + 1]? with
        | none => simp [hv] at h
        | some x =>
          simp only [hv] at h
          cases hnm : decodeNumber w x with
          | none => simp [hnm] at h
          | some n =>
            simp only [hnm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨0, 1, by omega, Nat.zero_le _, fun F acc => ?_, fun e _ => ?_⟩
            · rw [walk_two (by omega) hw h3 (num_tag hnm), Nat.max_zero]
            · rw [← h0, decodeValue, decodeValue, cut_words, hw]
              simp only [if_neg h1, if_neg h2, if_neg h3]
    · have h0 := h
      rw [decodeElements] at h
      split at h
      · rename_i hic
        simp only [Option.some.injEq] at h
        subst h
        have : i = close := by simpa using hic
        subst this
        refine ⟨0, 0, by omega, Nat.zero_le _, fun F acc => ?_, fun e _ => ?_⟩
        · rw [Nat.add_zero, Nat.max_zero]
        · rw [decodeElements, if_pos hic]
      rename_i hic
      cases hd : decodeValue t f i with
      | none => simp [hd] at h
      | some p =>
        obtain ⟨d, nx⟩ := p
        simp only [hd] at h
        split at h
        · rename_i hnx
          cases hr : decodeElements t f nx close with
          | none => simp [hr] at h
          | some ds =>
            simp only [hr, Option.map_some, Option.some.injEq] at h
            subst h
            have hlen := (decode_len t f).1 _ _ _ hd
            obtain ⟨aV, kV, hkV, haV, hwV, hcV⟩ := ihV _ _ _ hd (by omega)
            obtain ⟨aE, kE, hkE, haE, hwE, hcE⟩ := ihE _ _ _ hr hstop
            refine ⟨max aV aE, kV + kE, by omega, by omega, fun F acc => ?_, fun e hae => ?_⟩
            · rw [show F + (kV + kE) = (F + kE) + kV by omega, hwV, hwE,
                show max (max acc aV) aE = max acc (max aV aE) by omega]
            · rw [decodeElements, if_neg hic, hcV e (by omega)]
              simp only [if_pos hnx, hcE e (by omega), Option.map_some]
        · simp at h
    · rw [decodeMembers] at h
      split at h
      · rename_i hic
        simp only [Option.some.injEq] at h
        subst h
        have : i = close := by simpa using hic
        subst this
        refine ⟨0, 0, by omega, Nat.zero_le _, fun F acc => ?_, fun e _ => ?_⟩
        · rw [Nat.add_zero, Nat.max_zero]
        · rw [decodeMembers, if_pos hic]
      rename_i hic
      cases hk : decodeString t i with
      | none => simp [hk] at h
      | some key =>
        simp only [hk] at h
        cases hd : decodeValue t f (i + 1) with
        | none => simp [hd] at h
        | some p =>
          obtain ⟨d, nx⟩ := p
          simp only [hd] at h
          split at h
          · rename_i hnx
            cases hr : decodeMembers t f nx close with
            | none => simp [hr] at h
            | some ds =>
              simp only [hr, Option.map_some, Option.some.injEq] at h
              subst h
              have hlen := (decode_len t f).1 _ _ _ hd
              have htl : 1 ≤ tlen d := by cases d <;> simp [tlen] <;> omega
              obtain ⟨w, len, hw, ht, hu, hlt, hcS⟩ := se_string hk
              obtain ⟨aV, kV, hkV, haV, hwV, hcV⟩ := ihV _ _ _ hd (by omega)
              obtain ⟨aE, kE, hkE, haE, hwE, hcE⟩ := ihM _ _ _ hr hstop
              refine ⟨max (max (payload w + 4 + len + 1) aV) aE, 1 + kV + kE, by omega,
                by omega, fun F acc => ?_, fun e hae => ?_⟩
              · rw [show F + (1 + kV + kE) = (F + kE + kV) + 1 by omega,
                  walk_str (by omega) hw ht hu, hwV, hwE,
                  show max (max (max acc (payload w + 4 + len + 1)) aV) aE =
                    max acc (max (max (payload w + 4 + len + 1) aV) aE) by omega]
              · rw [decodeMembers, if_neg hic, hcS e (by omega)]
                simp only [hcV e (by omega), if_pos hnx, hcE e (by omega), Option.map_some]
          · simp at h

end SimdJson.Exe.StringsEnd

open SimdJson.Format SimdJson.Exe.StringsEnd in
/-- **Only the strings in use matter.** -/
theorem SimdJson.Exe.strings_end : SimdJson.Exe.StringsEndStatement := by
  intro t v hn ht
  have ht0 := ht
  unfold TapeImage.Holds decodeTape at ht
  dsimp only at ht
  split at ht
  · simp at ht
  rename_i hn3
  split at ht
  · rename_i hroot
    cases hd : Tape.decodeValue t (2 * t.words.size + 2) 1 with
    | none => simp [hd] at ht
    | some p =>
      obtain ⟨d, nx⟩ := p
      simp only [hd] at ht
      split at ht
      · rename_i hnx
        simp only [Option.some.injEq] at ht
        subst ht
        have hnx' : nx = t.words.size - 1 := by simpa using hnx
        subst hnx'
        obtain ⟨a, k, hk, ha, hwalk, hcut⟩ :=
          (se_main t (t.words.size - 1) hn _).1 _ _ _ hd (Nat.le_refl _)
        refine ⟨a, ?_, ha, ?_⟩
        · unfold SimdJson.Exe.stringsEnd
          have := hwalk (t.words.size - k) 0
          rw [show t.words.size - k + k = t.words.size by omega] at this
          rw [this, walk_stop (Nat.le_refl _), Nat.zero_max]
        · show decodeTape (cut t a) = some d
          rw [← ht0]
          unfold decodeTape
          simp only [cut_words, hcut a (Nat.le_refl _), hd]
          rfl
      · simp at ht
  · simp at ht
