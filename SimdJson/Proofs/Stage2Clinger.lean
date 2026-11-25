import SimdJson.Proofs.Clinger.Main
import SimdJson.Proofs.Stage2NumberInterface

/-!
# Clinger's fast path is exact under the ISA model

`ucvtf d0, x14` of a significand `sig < 10^14` followed by `fdiv d0, d0, d1` with the table's
`double(10^f)` (`1 ≤ f ≤ 13`) gives the double nearest `sig / 10^f`.

The proof (in `Clinger/`): `ucvtf` of `0 < n < 2^53` is the exact double `exactBits n`
(`ucvtf_exact`); the thirteen table entries are `exactBits (10^f)` (`pow10_eq`, by kernel
computation); `fpDiv64` of two exact doubles of `0 < a, b < 2^53` is `binary64Bits a b`
(`div_exact`), because `roundDyadic` applied to the long quotient of the significands with its
sticky bit (`rd_trunc`) is the rounding characterised by `binary64Bits_of_trunc`.
-/

namespace SimdJson.Stage2

theorem clinger : ClingerStatement :=
  fun sig f hs hf1 hf2 => SimdJson.Proofs.Clinger.clinger_core sig f hs hf1 hf2

end SimdJson.Stage2
