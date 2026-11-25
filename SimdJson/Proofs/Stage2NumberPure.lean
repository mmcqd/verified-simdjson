import SimdJson.Proofs.Stage2FallbackCorrect
import SimdJson.Proofs.Stage2NumberCorrect
import SimdJson.Proofs.Stage2FloatCorrect

/-!
# The kernel's number parsing computes the specification's number rule

The pure half of the number proof, assembled: the transcriptions in `Model/Stage2Number.lean`
(fast parser, generic parser, Eisel–Lemire arithmetic, exact fallback) agree with `numberAt`.
What remains for numbers is that the machine code computes those transcriptions.
-/

namespace SimdJson.Proofs

open SimdJson.Model.Stage2

/-- The generic parser computes the model's number rule. -/
theorem generic_number : GenericNumberCorrectStatement :=
  generic_number_correct el_general_correct exact_fallback_correct

/-- The fast parser agrees with the model's number rule, whatever the padding holds. -/
theorem fast_number : FastNumberCorrectStatement :=
  fast_number_correct el_inline_correct el_general_correct exact_fallback_correct

end SimdJson.Proofs
