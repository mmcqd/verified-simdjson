import SimdJson.Proofs.Stage2StrHandlers

/-!
# Big-integer routines: instruction decodes

The decode lemmas `stage2_decode_0x…` for the nine leaf routines of the exact float fallback,
`.Lbig_zero` … `.Lbig_sub` (`0x25cc` to `0x27ac`, the end of the program).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree stage2 [0x25cc → 0x27ac]

end SimdJson.Stage2
