import SimdJson.Proofs.Stage2StrHandlers

/-!
# The array number handler: instruction decodes (`an_decode_0x…`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree an [0x368 → 0x3cc]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree an [0x448 → 0x4d4]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree an [0x58c → 0x590]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree an [0x60c → 0x624]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree an [0x6c0 → 0x6d8]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree an [0x784 → 0x79c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree an [0x7a0 → 0x7b4]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree an [0x830 → 0x84c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree an [0x8c8 → 0x8e8]

end SimdJson.Stage2
