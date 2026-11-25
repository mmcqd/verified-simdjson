import SimdJson.Proofs.Stage2StrHandlers

/-!
# Exact fallback: instruction decodes

The decode lemmas `fb_decode_0x…` of `.Lfloat_exact_fallback` … `.Lfb_fail`
(`0x2174` to `0x25c8`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree fb [0x2174 → 0x22e0]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree fb [0x22e4 → 0x2468]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree fb [0x246c → 0x25c8]

end SimdJson.Stage2
