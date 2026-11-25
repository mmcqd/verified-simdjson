import SimdJson.Proofs.Stage2ArrLit

/-!
# Number mantissa, fraction paths: instruction decodes (Arr site)

`nf_decode_0x…` for the short fraction path (label `4:`, 0x3d0 → 0x444) and the long fraction
path (label `41:`, 0x4d8 → 0x588).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree nf [0x3d0 → 0x444]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree nf [0x4d8 → 0x588]

end SimdJson.Stage2
