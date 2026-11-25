import SimdJson.Proofs.Rfc.Utf8
import SimdJson.Proofs.Rfc.Sound
import SimdJson.Proofs.Rfc.Complete
import SimdJson.Exe.HeadlineProofs

/-!
# The theorems

The statements of `Headline.lean` and `Statement.lean`, proved outright: this file only puts the
parts together.
-/

namespace SimdJson.Exe

open SimdJson.Spec

/-- **The reference parser is the grammar**: `parseJson input = some value` exactly when `input`
    is a JSON text (RFC 8259, `JsonGrammar`) denoting `value`. -/
theorem grammar_iff : GrammarStatement := grammar_of utf8_iff grammar_sound grammar_complete

/-- **A JSON text denotes one value**: the grammar never gives a text two values. -/
theorem grammar_unique (text : List UInt8) (a b : Json)
    (ha : JsonGrammar text a) (hb : JsonGrammar text b) : a = b :=
  HeadlineProofs.grammar_functional_list grammar_iff text a b ha hb

end SimdJson.Exe
