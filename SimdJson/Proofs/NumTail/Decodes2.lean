import SimdJson.Proofs.Stage2StrHandlers

/-!
# Number tails: instruction decodes for the remaining sites

`ntail_decode_0x…` for the inline Eisel–Lemire sites `22:` (`0x7b8`) and `23:` (`0x850`) of the
array expansion of `NUMBER`, and for the object expansion: `21:` (`0x1110`), `6:` (`0x12dc`),
`22:` (`0x13b8`), `23:` (`0x1450`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree ntail [0x7b8 → 0x82c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree ntail [0x850 → 0x8c4]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree ntail [0x1110 → 0x1184]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree ntail [0x12dc → 0x1380]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree ntail [0x13b8 → 0x142c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree ntail [0x1450 → 0x14c4]

end SimdJson.Stage2
