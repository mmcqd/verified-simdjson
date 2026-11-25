import SimdJson.Proofs.Stage2StrInline

/-!
# Stage 2 objects: decode equations

The decode equations for `.Lo_lc`'s check, the three `OBJECT_OPEN` expansions,
`.Lobj_first_not_key`, and `.Lobject_first_field` with its `KEY_STUB 0`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree objkey [0xa90 → 0xb58]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree objkey [0xba0 → 0xc30]

end SimdJson.Stage2
