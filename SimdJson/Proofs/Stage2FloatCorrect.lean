import SimdJson.Proofs.Float.Inline

/-!
# The kernel's float conversion is correctly rounded

`elInline` (the inline fast path) and `elGeneral` (the general Eisel–Lemire routine) return
the correctly rounded binary64 whenever they return a result. The proofs are in
`SimdJson/Proofs/Float/`:

* `Round`: `binary64Bits` from a 54-bit truncation and bounds on the discarded part;
* `Tables`: facts about `powerOfFive128` and `⌊217706 q / 2^16⌋`, checked by kernel
  computation over `-342 ≤ q ≤ 308`;
* `Kernel`: the product windows and the general routine's tail;
* `General`, `Inline`: the two routines.
-/

namespace SimdJson.Proofs

open SimdJson.Model.Stage2 SimdJson.Proofs.Float

theorem el_inline_correct : ElInlineCorrectStatement := by
  intro sig q bits h0 h1 h
  rw [nearestBits_eq sig q h0]
  exact elInline_some sig q bits h0 h1 h

theorem el_general_correct : ElGeneralCorrectStatement := by
  intro sig q h0 h1
  have hr := elGeneral_rel sig q h0 h1
  rw [nearestBits_eq sig q h0]
  revert hr
  cases elGeneral sig q <;> exact id

end SimdJson.Proofs
