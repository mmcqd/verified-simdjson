import SimdJson.Proofs.Stage2ArrLit

/-!
# Number mantissa (entry and integer paths): instruction decodes

`nm_decode_0x…` for the entry and short integer path of `NUMBER` at both sites
(`0x2d8 → 0x364`, `0xd4c → 0xdd8`) and the long integer path (`0x628 → 0x6bc`,
`0x1228 → 0x12bc`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree nm [0x2d8 → 0x364]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree nm [0x628 → 0x6bc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree nm [0xd4c → 0xdd8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree nm [0x1228 → 0x12bc]

end SimdJson.Stage2
