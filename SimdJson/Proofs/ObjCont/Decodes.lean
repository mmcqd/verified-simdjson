import SimdJson.Proofs.Stage2Prog

/-!
# Stage 2 objects: decode equations for `.Lo_str` … `.Lo_str_slow` and `.Lobject_continue` …
`.Lobj_not_comma`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree oc [0xc34 → 0xd48]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree oc [0x17b0 → 0x186c]

end SimdJson.Stage2
