import SimdJson.Proofs.Rfc.Utf8
import SimdJson.Proofs.Rfc.Sound
import SimdJson.Proofs.Rfc.Complete
import SimdJson.Proofs.Rounding
import SimdJson.Proofs.PrintParse
import SimdJson.Exe.HeadlineProofs

/-!
# The theorems

The statements of `Headline.lean` and `Statement.lean`, proved outright: this file only puts the
parts together.
-/

namespace SimdJson.Exe

open SimdJson.Spec SimdJson.Format

/-- **The reference parser is the grammar**: `parseJson input = some value` exactly when `input`
    is a JSON text (RFC 8259, `JsonGrammar`) denoting `value`. -/
theorem grammar_iff : GrammarStatement := grammar_of utf8_iff grammar_sound grammar_complete

/-- **A JSON text denotes one value**: the grammar never gives a text two values. -/
theorem grammar_unique (text : List UInt8) (a b : Json)
    (ha : JsonGrammar text a) (hb : JsonGrammar text b) : a = b :=
  HeadlineProofs.grammar_functional_list grammar_iff text a b ha hb

/-- **Printing gives a JSON text of the value**: for a well-formed value `v`, `printJson v` is a
    JSON text, and the value it denotes becomes `v` again under `toDom`. -/
theorem print_is_json : PrintStatement := print_parses decimal_rounding nearest_unique

end SimdJson.Exe
