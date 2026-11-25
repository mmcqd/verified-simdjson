import SimdJson.Proofs.Stage2StrHandlers

/-!
# Number routines: instruction decodes

The decode lemmas `numr_decode_0x…` for `.Leisel_lemire_fast` … `.Lel_mant_ovf`
(`0x1d60` to `0x1eac`) and for `.Lnum_generic0` … `.Lng_fail` (`0x1eb0` to `0x2170`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
gen_decodes stage2Tree numr [0x1d60 → 0x1eac]

end SimdJson.Stage2
