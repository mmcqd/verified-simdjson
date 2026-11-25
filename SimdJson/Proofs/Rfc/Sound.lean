import SimdJson.Proofs.Rfc.Sound.Values
import SimdJson.Proofs.Rfc.Sound.Examples
import SimdJson.Exe.Headline

/-!
# The parser accepts only what the grammar allows

`grammar_sound : GrammarSoundStatement`: whatever `parseText` accepts is a JSON text by the
grammar of RFC 8259 (`Spec/Grammar.lean`), denoting the same value. The work is in
`Sound/Lexical.lean` (whitespace, numbers, strings) and `Sound/Values.lean` (values, arrays,
objects); `Sound/Examples.lean` has two derivations written out by hand.
-/

namespace SimdJson.Exe

open SimdJson.Spec SimdJson.Spec.Grammar SimdJson.Proofs.Rfc.Sound

theorem grammar_sound : GrammarSoundStatement := by
  intro s value h
  unfold parseText at h
  generalize hp : parseValue (parseFuel s.length) (skipWs s) = o at h
  rcases o with _ | ⟨v, rest⟩
  · cases h
  simp only at h
  by_cases he : (skipWs rest).isEmpty = true
  · simp only [he, ite_true, Option.some.injEq] at h
    subst h
    obtain ⟨t, hs, hV⟩ := (values_spec _).1 _ _ _ hp
    obtain ⟨ws0, h0, hs0⟩ := skipWs_split s
    obtain ⟨ws1, h1, hs1⟩ := skipWs_split rest
    rw [List.isEmpty_iff.mp he] at hs1
    refine ⟨ws0, t, ws1, h0, hV, h1, ?_⟩
    rw [hs0, hs, hs1]
    simp
  · simp [he] at h

end SimdJson.Exe
