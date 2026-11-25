import SimdJson.Proofs.Stage2StrHandlers

/-! # Numbers in objects: the decode of `.Lnum_generic0` (`mov x15, #0` at `0x1eb0`) -/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree onum [0x1eb0 → 0x1eb0]

end SimdJson.Stage2
