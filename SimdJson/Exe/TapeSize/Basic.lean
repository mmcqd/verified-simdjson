import SimdJson.Proofs.Stage2ModelCorrect
import SimdJson.Proofs.Stage1Correct

/-!
# The size of a tape that holds a value

* `size_of_holds`: a tape that holds `v` has exactly `tlen v + 2` words (`tlen` is the count the
  model-correctness proof uses: 1 for null, booleans and strings, 2 for numbers, `2 + Σ` for
  arrays, `2 + Σ (1 + value)` for objects). The decoder pins every entry's end.
* `tlen_le`: for an input shorter than `2^31` bytes whose value is `v`, `tlen v` is at most twice
  the number of Stage 1's indices; this is the tape bound `RootOK` carries in the model proof.
-/

namespace SimdJson.Exe.TapeSize

open SimdJson.Spec SimdJson.Format SimdJson.Format.Tape SimdJson.Model.Stage2
open SimdJson.Proofs.ModelCorrect

/-- Every decoded entry ends where its `tlen` says. -/
theorem decode_len (t : TapeImage) : ∀ fuel : Nat,
    (∀ i v next, decodeValue t fuel i = some (v, next) → next = i + tlen v) ∧
    (∀ i close vs, decodeElements t fuel i close = some vs → close = i + tlenE vs) ∧
    (∀ i close ms, decodeMembers t fuel i close = some ms → close = i + tlenM ms) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun i v next h => ?_, fun i close vs h => ?_, fun i close ms h => ?_⟩ <;>
      simp [decodeValue, decodeElements, decodeMembers] at h
  | succ f ih =>
    obtain ⟨ihV, ihE, ihM⟩ := ih
    refine ⟨fun i v next h => ?_, fun i close vs h => ?_, fun i close ms h => ?_⟩
    · rw [decodeValue] at h
      cases hw : t.words[i]? with
      | none => simp [hw] at h
      | some w =>
        simp only [hw] at h
        by_cases h1 : (tag w == tagArrayOpen) = true
        · rw [if_pos h1] at h
          cases hm : matchingClose t i w tagArrayClose with
          | none => simp [hm] at h
          | some cc =>
            obtain ⟨cl, count⟩ := cc
            simp only [hm] at h
            cases he : decodeElements t f (i + 1) cl with
            | none => simp [he] at h
            | some vs =>
              simp only [he] at h
              split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have := ihE _ _ _ he
                simp only [tlen]; omega
              · simp at h
        rw [if_neg h1] at h
        by_cases h2 : (tag w == tagObjectOpen) = true
        · rw [if_pos h2] at h
          cases hm : matchingClose t i w tagObjectClose with
          | none => simp [hm] at h
          | some cc =>
            obtain ⟨cl, count⟩ := cc
            simp only [hm] at h
            cases he : decodeMembers t f (i + 1) cl with
            | none => simp [he] at h
            | some ms =>
              simp only [he] at h
              split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have := ihM _ _ _ he
                simp only [tlen]; omega
              · simp at h
        rw [if_neg h2] at h
        by_cases h3 : (tag w == tagString) = true
        · rw [if_pos h3] at h
          cases hs : decodeString t i with
          | none => simp [hs] at h
          | some s =>
            simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl
        rw [if_neg h3] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
        cases hv : t.words[i + 1]? with
        | none => simp [hv] at h
        | some x =>
          simp only [hv] at h
          cases hn : decodeNumber w x with
          | none => simp [hn] at h
          | some n =>
            simp only [hn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rfl
    · rw [decodeElements] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp only [tlenE]
        simp only [beq_iff_eq] at *; omega
      cases hd : decodeValue t f i with
      | none => simp [hd] at h
      | some p =>
        obtain ⟨d, nx⟩ := p
        simp only [hd] at h
        split at h
        · cases hr : decodeElements t f nx close with
          | none => simp [hr] at h
          | some ds =>
            simp only [hr, Option.map_some, Option.some.injEq] at h
            subst h
            have h1 := ihV _ _ _ hd
            have h2 := ihE _ _ _ hr
            simp only [tlenE]; omega
        · simp at h
    · rw [decodeMembers] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        simp only [tlenM]
        simp only [beq_iff_eq] at *; omega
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
          · cases hr : decodeMembers t f nx close with
            | none => simp [hr] at h
            | some ds =>
              simp only [hr, Option.map_some, Option.some.injEq] at h
              subst h
              have h1 := ihV _ _ _ hd
              have h2 := ihM _ _ _ hr
              simp only [tlenM]; omega
          · simp at h

/-- **A tape that holds `v` has `tlen v + 2` words.** -/
theorem size_of_holds {t : TapeImage} {v : DomValue} (h : t.Holds v) :
    t.words.size = tlen v + 2 := by
  unfold TapeImage.Holds decodeTape at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · cases hd : decodeValue t (2 * t.words.size + 2) 1 with
    | none => simp [hd] at h
    | some p =>
      obtain ⟨d, nx⟩ := p
      simp only [hd] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        have h1 := (decode_len t _).1 _ _ _ hd
        simp only [beq_iff_eq] at *
        omega
      · simp at h
  · simp at h

/-- **The value of a short input needs at most two tape words per index** (the bound of
    `RootOK` in the model proof). -/
theorem tlen_le {input : ByteArray} {v : DomValue} (hsize : input.size < 2 ^ 31)
    (hv : (parseJson input).bind toDom = some v) :
    tlen v ≤ 2 * (stage1IndexGlobal input).indices.size := by
  have hutf : isValidUtf8 input = true := by
    cases h : isValidUtf8 input
    · simp [parseJson, h] at hv
    · rfl
  have hidx : (inputOf input).idx.toList = ix C0 (inputOf input).bytes.toList 0 :=
    indices_eq_ix input
  have hN : (inputOf input).bytes.size < 2 ^ 31 := hsize
  have hn : (inputOf input).idx.size < 2 ^ 31 := by
    have := ix_length_le C0 (inputOf input).bytes.toList 0
    rw [← hidx] at this
    simp only [Array.length_toList] at this
    omega
  have hroot := root_main hn hN hidx
  have hsizeEq : (inputOf input).bytes.size = input.size := rfl
  rw [hsizeEq] at hroot
  change RootRel (inputOf input) (parseFuel input.size) (skipWs input.data.toList)
    (start (inputOf input)) at hroot
  rw [spec_root input hutf] at hv
  cases hpv : pv (parseFuel input.size) (skipWs input.data.toList) with
  | none => rw [hpv] at hv; simp at hv
  | some dr =>
    obtain ⟨d, rest⟩ := dr
    rw [hpv] at hv
    simp only at hv
    by_cases hr : skipWs rest = []
    · rw [if_pos hr] at hv
      simp only [Option.some.injEq] at hv
      subst hv
      obtain ⟨s', ht, -, -, htsz, -, -⟩ := (hroot.2 d rest hpv).2 hr
      have hs : s'.tape.size = 1 + tlen d := by
        rw [← Array.length_toList, ht]; simp [encT_length]; omega
      have : (inputOf input).idx.size = (stage1IndexGlobal input).indices.size := rfl
      omega
    · rw [if_neg hr] at hv
      simp at hv

/-- **The tape bound, for inputs shorter than `2^31` bytes.** -/
theorem tape_size_of_lt (input : ByteArray) (t : TapeImage) (v : DomValue)
    (hsize : input.size < 2 ^ 31) (hv : (parseJson input).bind toDom = some v)
    (ht : t.Holds v) :
    t.words.size ≤ 2 * (stage1IndexGlobal input).indices.size + 2 := by
  have h1 := size_of_holds ht
  have h2 := tlen_le hsize hv
  omega

end SimdJson.Exe.TapeSize
