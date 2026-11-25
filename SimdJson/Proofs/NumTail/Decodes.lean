import SimdJson.Proofs.Stage2StrHandlers

/-!
# Number tails: instruction decodes

Decode equations `ntail_decode_0x…` for the array expansion of `NUMBER`: the inline
Eisel–Lemire site at `21:` (`0x594 … 0x608`) and the exponent parser at `6:` (`0x6dc … 0x780`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree ntail [0x594 → 0x608]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree ntail [0x6dc → 0x780]

end SimdJson.Stage2
