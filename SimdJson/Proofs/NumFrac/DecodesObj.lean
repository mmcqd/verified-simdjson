import SimdJson.Proofs.Stage2ArrLit

/-!
# Number mantissa, fraction paths: instruction decodes (Obj site)

`nf_decode_0x…` for the short fraction path (label `4:`, 0xec8 → 0xf3c) and the long fraction
path (label `41:`, 0x1054 → 0x1104).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree nf [0xec8 → 0xf3c]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree nf [0x1054 → 0x1104]

end SimdJson.Stage2
