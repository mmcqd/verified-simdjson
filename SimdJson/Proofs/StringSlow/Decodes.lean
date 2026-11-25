import SimdJson.Proofs.Stage2StrHandlers

/-!
# `.Lstring_slow`: instruction decodes

The decode lemmas `stage2_decode_0x…` for the whole routine `.Lstring_slow` …
`.Lstring_copy_long` (`0x19dc` to `0x1d50`), generated once here so that every file about the
routine can share them.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree stage2 [0x19dc → 0x1d50]

end SimdJson.Stage2
