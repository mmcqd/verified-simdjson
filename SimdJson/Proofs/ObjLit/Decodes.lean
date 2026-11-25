import SimdJson.Proofs.ObjLit.Comma

/-!
# Stage 2 objects: decode equations for `.Lo_true`, `.Lo_null`, `.Lo_false`, and the failing
path of `.Lobject_continue` (`NEXT; cmp w10, #','; b.ne .Lobj_not_comma` and
`.Lobj_not_comma`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree olit [0x17b0 → 0x17bc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree olit [0x1864 → 0x186c]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree olit [0x1504 → 0x15e0]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree olit [0x15e4 → 0x16c0]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree olit [0x16c4 → 0x17a8]

end SimdJson.Stage2
