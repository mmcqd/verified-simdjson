import SimdJson.Proofs.ModelCorrect.Root

/-!
# The model of Stage 2 is right

`model_correct : ModelCorrectStatement`: on every input Stage 1 accepts, the executable model
`SimdJson.Model.Stage2.run` produces a tape that decodes to `(parseJson input).bind toDom`, and
fails exactly when that is `none`.

The proof (in `Proofs/ModelCorrect/`) describes Stage 1's index list as a list recursion
(`Index`), relates the model's scalar and string readers to the specification's (`Strings`,
`Bytes`, `Numbers`), shows that the decoder reads back what the model writes (`Encode`), and then
simulates the specification's recursive descent step by step (`Sim`, `Value`, `Lists`, `Root`),
with the model's eventual result `E` (`Eval`) as the bridge.
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

theorem ix_length_le : ∀ (st : SimdJson.Spec.Stage1State) (l : List UInt8) (off : Nat),
    (ix st l off).length ≤ l.length
  | _, [], _ => by simp [ix]
  | st, b :: t, off => by
    have := ix_length_le (stage1StepGlobal st b).2 t (off + 1)
    simp only [ix]; split <;> simp <;> omega

/-- `parseJson` followed by `toDom`, at the root. -/
theorem spec_root (input : ByteArray) (hutf : isValidUtf8 input = true) :
    (parseJson input).bind toDom =
      match pv (parseFuel input.size) (skipWs input.data.toList) with
      | none => none
      | some (d, rest) => if skipWs rest = [] then some d else none := by
  unfold parseJson pv
  rw [if_pos hutf]
  cases parseValue (parseFuel input.size) (skipWs input.data.toList) with
  | none => rfl
  | some x =>
    obtain ⟨v, rest⟩ := x
    simp only
    by_cases hr : skipWs rest = []
    · simp only [hr, List.isEmpty_nil, ite_true, Option.bind_some]
      cases toDom v <;> simp [hr]
    · have : (skipWs rest).isEmpty = false := by
        cases h : skipWs rest with
        | nil => exact absurd h hr
        | cons _ _ => rfl
      simp only [this, Bool.false_eq_true, ite_false, Option.bind_none, hr]
      cases toDom v <;> simp [hr]

/-- **The final tape decodes to the root value.** -/
theorem decode_final {s : S} {d : DomValue} (ht : s.tape.toList = 0 :: encT d 1 0)
    (hs : s.str.toList = encS d) (hok : DomOK d) (htsz : s.tape.size < 2 ^ 32)
    (hssz : s.str.size < 2 ^ 56) (strbuf : ByteArray)
    (hsb : strbuf.data.extract 0 s.str.size = s.str) :
    decodeTape { words := (finalOf s).1, strbuf := strbuf } = some d := by
  have hsz : s.tape.size = 1 + tlen d := by
    rw [← Array.length_toList, ht]; simp [encT_length]; omega
  have hw : (finalOf s).1.toList =
      Tape.word Tape.tagRoot (tlen d + 2) :: (encT d 1 0 ++ [Tape.word Tape.tagRoot 0]) := by
    simp only [finalOf, Array.toList_setIfInBounds, Array.toList_push, ht, hsz]
    simp only [List.cons_append, List.set_cons_zero]
    congr 2; omega
  have hn : (finalOf s).1.size = tlen d + 2 := by
    rw [← Array.length_toList, hw]; simp [encT_length]
  have hpos := tlen_pos d
  have hW : At (finalOf s).1.toList 1 (encT d 1 0) := by
    rw [hw]; exact ⟨[Tape.word Tape.tagRoot 0], by simp⟩
  have hB : At strbuf.data.toList 0 (encS d) := by
    refine ⟨strbuf.data.toList.drop (encS d).length, ?_⟩
    have h1 : (strbuf.data.extract 0 s.str.size).toList = s.str.toList := by rw [hsb]
    rw [Array.toList_extract, List.extract_eq_drop_take, hs] at h1
    have hl : s.str.size = (encS d).length := by rw [← Array.length_toList, hs]
    rw [hl] at h1
    simp only [List.drop_zero, Nat.sub_zero] at h1 ⊢
    conv => lhs; rw [← List.take_append_drop (encS d).length strbuf.data.toList]
    rw [h1]
  have hstr : s.str.size = (encS d).length := by rw [← Array.length_toList, hs]
  have hdec := dec_value { words := (finalOf s).1, strbuf := strbuf } d 1 0
    (2 * (finalOf s).1.size + 2) hok hW hB (by omega) (by omega) (by omega)
  unfold decodeTape
  simp only [hn]
  rw [if_neg (by omega)]
  have h0 : (finalOf s).1[0]? = some (Tape.word Tape.tagRoot (tlen d + 2)) := by
    rw [← Array.getElem?_toList, hw]; rfl
  have hlast : (finalOf s).1[tlen d + 2 - 1]? = some (Tape.word Tape.tagRoot 0) := by
    rw [← Array.getElem?_toList, hw]
    rw [show tlen d + 2 - 1 = (encT d 1 0).length + 1 by rw [encT_length]; omega]
    simp
  simp only [h0, hlast, beq_self_eq_true, Bool.and_self, ite_true]
  rw [hn] at hdec
  rw [hdec]
  simp only
  rw [if_pos (by simp; omega)]

end SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format SimdJson.Proofs.ModelCorrect in
/-- **The model is right.** -/
theorem SimdJson.Proofs.model_correct : ModelCorrectStatement := by
  intro input hsize hutf _hunc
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
  rw [spec_root input hutf, run_eq_E]
  change RootRel (inputOf input) (parseFuel input.size) (skipWs input.data.toList)
    (start (inputOf input)) at hroot
  cases hpv : pv (parseFuel input.size) (skipWs input.data.toList) with
  | none => exact hroot.1 hpv
  | some dr =>
    obtain ⟨d, rest⟩ := dr
    by_cases hr : skipWs rest = []
    · simp only [hr, ite_true]
      obtain ⟨s', ht, hs, hok, htsz, hssz, hE⟩ := (hroot.2 d rest hpv).2 hr
      refine ⟨(finalOf s').1, (finalOf s').2, hE, fun strbuf hsb => ?_⟩
      exact decode_final ht hs hok (by omega) (by omega) strbuf hsb
    · simp only [hr, ite_false]
      exact (hroot.2 d rest hpv).1 hr
