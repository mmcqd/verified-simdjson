import SimdJson.Proofs.NumMant.EntryObj
import SimdJson.Proofs.NumMant.LongObj

/-!
# Stage 2 numbers: the mantissa phase of `NUMBER` — entry and integer paths

* `NumMant.num_entry_arr`, `NumMant.num_entry_obj`: from `.La_num` / `.Lo_num` to `.Lfail`,
  label `91:` (long integer path), label `4:` (fraction paths) or label `50:`
  (`fastMant = .int v q`).
* `NumMant.num_long_arr`, `NumMant.num_long_obj`: from label `91:` to `.Lfail`, label `9:`
  (`fastMant = .generic`) or label `50:` (`fastMant = .int v q`).
* The pure NEON facts: `NumMant.digits_eq` (`v2 = digitLanes`), `NumMant.mask_eq`
  (`x13 = nibbleMask`), `NumMant.mask_zero_iff`, `NumMant.mask_ctz`, `NumMant.short_conv`,
  `NumMant.long_conv_lo`, `NumMant.long_conv_hi`.
-/
