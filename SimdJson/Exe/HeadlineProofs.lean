import SimdJson.Exe.Headline
import ProofLib.Process

/-!
# The headline statements, from the machine-code theorem and the pure ingredients

* `grammar_of`: `Utf8Statement`, `GrammarSoundStatement`, `GrammarCompleteStatement` give
  `GrammarStatement`.
* `grammar_functional`: a text denotes at most one value.
* `exe_parses_json_or_stops_of`, `exe_parses_json_of`: `ExeCorrectStatement` in terms of the
  grammar (`Answer`).
* `round_trip_of`: printing then parsing gives the value back.
* `exe_parses_json_final`, `round_trip_final`: the same with everything discharged except the
  statements still being proved.
-/

namespace SimdJson.Exe

open Arm64 Arm64.Process ProofLib SimdJson.Spec SimdJson.Format

namespace HeadlineProofs

theorem size_eq_length (b : ByteArray) : b.size = b.data.toList.length :=
  (Array.length_toList (xs := b.data)).symm

theorem parseJson_eq (input : ByteArray) :
    parseJson input = if isValidUtf8 input then parseText input.data.toList else none := by
  unfold parseJson parseText
  rw [size_eq_length]
  rfl

theorem eq_empty_of_size_eq_zero (b : ByteArray) (h : b.size = 0) : b = ByteArray.empty := by
  cases b with
  | mk data =>
    have : data = #[] := Array.eq_empty_of_size_eq_zero h
    subst this
    rfl

theorem toByteArray_toList (l : List (BitVec 8)) :
    (toByteArray l).data.toList = l.map UInt8.ofBitVec := by
  simp [toByteArray]

theorem toByteArray_size (l : List (BitVec 8)) : (toByteArray l).size = l.length := by
  rw [size_eq_length, toByteArray_toList, List.length_map]

theorem ofList_toList (s : List UInt8) : (⟨s.toArray⟩ : ByteArray).data.toList = s := by
  simp

/-- `Correct`, read through `GrammarStatement`, is `Answer`. -/
theorem answer_of_correct (hG : GrammarStatement) (l : List (BitVec 8)) (c : Nat)
    (out : ByteArray) (h : Correct (toByteArray l) c out) :
    Answer (l.map UInt8.ofBitVec) c out := by
  have hG' : ∀ j, parseJson (toByteArray l) = some j ↔
      JsonGrammar (l.map UInt8.ofBitVec) j := by
    intro j
    rw [← toByteArray_toList]
    exact hG _ j
  have hlen : (l.map UInt8.ofBitVec).length = (toByteArray l).size := by
    rw [toByteArray_size, List.length_map]
  unfold Correct at h
  by_cases hlim : inputLimit ≤ (toByteArray l).size
  · simp only [hlim, ↓reduceIte] at h
    obtain ⟨rfl, hs⟩ := h
    rw [eq_empty_of_size_eq_zero out hs]
    exact Answer.tooLong (by rw [hlen]; exact hlim)
  · simp only [hlim, ↓reduceIte] at h
    have hlt : (l.map UInt8.ofBitVec).length < inputLimit := by
      rw [hlen]; exact Nat.lt_of_not_le hlim
    cases hp : parseJson (toByteArray l) with
    | none =>
      rw [hp] at h
      obtain ⟨rfl, hs⟩ := h
      rw [eq_empty_of_size_eq_zero out hs]
      refine Answer.notJson hlt fun j hj => ?_
      rw [(hG' j).2 hj] at hp
      cases hp
    | some j =>
      have hj := (hG' j).1 hp
      rw [hp] at h
      cases hd : toDom j with
      | none =>
        simp only [Option.bind_some, hd] at h
        obtain ⟨rfl, hs⟩ := h
        rw [eq_empty_of_size_eq_zero out hs]
        exact Answer.unrepresentable hlt hj hd
      | some v =>
        simp only [Option.bind_some, hd] at h
        obtain ⟨rfl, hdec⟩ := h
        exact Answer.parsed hlt hj hd hdec

/-- A list of bytes denotes at most one value. -/
theorem grammar_functional_list (hG : GrammarStatement) (s : List UInt8) (a b : Json)
    (ha : JsonGrammar s a) (hb : JsonGrammar s b) : a = b := by
  rw [← ofList_toList s] at ha hb
  have h1 := (hG _ a).2 ha
  have h2 := (hG _ b).2 hb
  rw [h1] at h2
  exact Option.some.inj h2

end HeadlineProofs

open HeadlineProofs

/-- **The reference parser is right.** -/
theorem grammar_of (hUtf8 : Utf8Statement) (hSound : GrammarSoundStatement)
    (hComplete : GrammarCompleteStatement) : GrammarStatement := by
  intro input value
  rw [parseJson_eq]
  by_cases hv : isValidUtf8 input = true
  · simp only [hv, ↓reduceIte]
    have hu := (hUtf8 input).1 hv
    exact ⟨fun h => ⟨hu, hSound _ _ h⟩, fun h => hComplete _ _ h.text⟩
  · simp only [hv]
    refine ⟨fun h => (by cases h), fun h => absurd ((hUtf8 input).2 h.utf8) hv⟩

/-- **A text denotes at most one value.** -/
theorem grammar_functional (hG : GrammarStatement) :
    ∀ (input : ByteArray) (a b : Json),
      JsonGrammar input.data.toList a → JsonGrammar input.data.toList b → a = b :=
  fun input a b => grammar_functional_list hG input.data.toList a b

/-- **The executable parses JSON or stops for lack of memory.** -/
theorem exe_parses_json_or_stops_of (hG : GrammarStatement) (h : ExeCorrectStatement) :
    ExeParsesJsonOrStopsStatement :=
  ElfRunsTo.mono h (fun _ hi => hi)
    (fun inputs _ _ ⟨hs, he, hc⟩ => ⟨hs, he, answer_of_correct hG inputs.stdin _ _ hc⟩)
    (fun _ _ _ ho => ho)

/-- **Given enough memory, the executable parses JSON.** -/
theorem exe_parses_json_of (h : ExeParsesJsonOrStopsStatement) : ExeParsesJsonStatement :=
  ElfRunsTo.mono h (fun _ hi => hi.1) (fun _ _ _ hp => hp)
    (fun _ _ hi ho => absurd hi.2 (Nat.not_le_of_lt ho))

/-- **Round trip.** -/
theorem round_trip_of (hG : GrammarStatement) (hP : PrintStatement)
    (h : ExeParsesJsonStatement) : RoundTripStatement := by
  intro v hwf hsize
  obtain ⟨json, hjson, hdom⟩ := hP v hwf
  refine ElfRunsTo.mono h (pre' := fun inputs => inputs.Valid ∧
      stdinText inputs = (printJson v).data.toList ∧
      memoryNeeded (printJson v).size ≤ inputs.physMemAvail) ?_ ?_ ?_
  · intro inputs ⟨hv, ht, hm⟩
    refine ⟨hv, ?_⟩
    have : inputs.stdin.length = (printJson v).size := by
      rw [size_eq_length, ← ht, stdinText, List.length_map]
    rw [this]; exact hm
  · intro inputs out ⟨_, ht, _⟩ ⟨hs, he, ha⟩
    rw [ht] at ha
    generalize hc : out.exitCode.toNat = c at ha
    generalize hout : toByteArray out.stdout = o at ha
    cases ha with
    | parsed _ hj hd hdec =>
      have := grammar_functional_list hG _ _ _ hj hjson
      subst this
      rw [hdom] at hd
      cases hd
      refine ⟨?_, hs, he, hdec⟩
      apply BitVec.eq_of_toNat_eq
      simpa using hc
    | unrepresentable _ hj hd =>
      have := grammar_functional_list hG _ _ _ hj hjson
      subst this
      rw [hdom] at hd
      cases hd
    | notJson _ hn => exact absurd hjson (hn json)
    | tooLong hl =>
      rw [← size_eq_length] at hl
      exact absurd hsize (Nat.not_lt_of_le hl)
  · intro _ _ _ ho; exact ho.elim

/-- **Both headline statements about parsing**, from the machine-code theorem and the pure
    ingredients. -/
theorem exe_parses_json_final (hUtf8 : Utf8Statement) (hSound : GrammarSoundStatement)
    (hComplete : GrammarCompleteStatement) (h : ExeCorrectStatement) :
    ExeParsesJsonStatement ∧ ExeParsesJsonOrStopsStatement :=
  have hO := exe_parses_json_or_stops_of (grammar_of hUtf8 hSound hComplete) h
  ⟨exe_parses_json_of hO, hO⟩

/-- **Round trip**, from the machine-code theorem and the pure ingredients. -/
theorem round_trip_final (hUtf8 : Utf8Statement) (hSound : GrammarSoundStatement)
    (hComplete : GrammarCompleteStatement) (hP : PrintStatement) (h : ExeCorrectStatement) :
    RoundTripStatement :=
  round_trip_of (grammar_of hUtf8 hSound hComplete) hP
    (exe_parses_json_final hUtf8 hSound hComplete h).1

end SimdJson.Exe
