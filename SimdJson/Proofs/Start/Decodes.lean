import ProofLib.GenDecodes
import SimdJson.Proofs.Stage2Prog

/-!
# Stage 2 entry: decode equations

The prologue of `_simdjson_stage2` (to the first `NEXT` and the root dispatch), `.Lr_lb`
(`ARRAY_OPEN 0`), and `.Lroot_scalar` … `.Lroot_string_slow`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree st [0x0 → 0x158]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree st [0x1f8 → 0x240]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree st [0x1870 → 0x1978]

end SimdJson.Stage2
