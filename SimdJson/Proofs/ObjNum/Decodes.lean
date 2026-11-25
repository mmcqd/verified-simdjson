import SimdJson.Proofs.Stage2StrHandlers

/-!
# Numbers in objects: instruction decodes for the stretches of `.Lo_num` between the proved pieces

`onum_decode_0x…`: the integer tail (`50:` at `0xddc`, with its `OBJ_COMMA_KEY`), the short
fraction tail (`0xf40`, with its `OBJ_COMMA_KEY`), the long fraction tail (`0x1108`, `20:`), the
`OBJ_COMMA_KEY` at `27:` (`0x1188`), the three-way branch after the exponent (`0x1384`), the
zero and slow labels of the inline conversions, `28:`, `9:` and the key stubs.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree onum [0xddc → 0xec4]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree onum [0xf40 → 0x1050]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree onum [0x1108 → 0x110c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree onum [0x1188 → 0x1224]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree onum [0x12c0 → 0x12d8]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree onum [0x1384 → 0x13b4]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree onum [0x1430 → 0x144c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree onum [0x14c8 → 0x1500]

end SimdJson.Stage2
