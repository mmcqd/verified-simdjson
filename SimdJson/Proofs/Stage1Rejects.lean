import SimdJson.Proofs.PipelineStatement
import SimdJson.Proofs.SlowString.Rejects

/-!
# Stage 1 rejects only what is not JSON

`Stage1RejectsStatement`: a text that ends inside a string, as Stage 1's reference scanner sees
it, is not a JSON text. The proof (`SlowString/Rejects.lean`) shows that every successful parse
step consumes bytes that keep the scanner outside a string and not escaped.
-/

namespace SimdJson.Pipeline

theorem stage1_rejects : Stage1RejectsStatement :=
  SimdJson.Proofs.SlowString.stage1_rejects_core

end SimdJson.Pipeline
