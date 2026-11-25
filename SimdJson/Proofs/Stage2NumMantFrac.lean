import SimdJson.Proofs.NumFrac.ShortSites
import SimdJson.Proofs.NumFrac.LongSites

/-!
# Stage 2 numbers: the mantissa phase of `NUMBER` — the two fraction paths

* `NumFrac.num_frac_short_arr`, `NumFrac.num_frac_short_obj`: from label `4:` (the exit
  `hfrac` of `NumMant.num_entry_arr` / `num_entry_obj`) to label `41:`, `.Lfail`, or the
  instruction after `ldrb w10, [x12]` with `fastMant = .frac false sig fl q` and
  `d1 = double(10^fl)`.
* `NumFrac.num_frac_long_arr`, `NumFrac.num_frac_long_obj`: from label `41:` to label `9:`
  (`fastMant = .generic`), `.Lfail`, or the instruction after `49:`'s `ldrb w10, [x12]` with
  `fastMant = .frac true sig f q` and `x13 = -f`.
* Pure facts: `NumFrac.nf_short_conv`, `NumFrac.nf_long_lo`, `NumFrac.nf_long_hi`,
  `NumFrac.nf_long_sig` (the `tbl` with the point skipped), `NumFrac.nf_shift_val`,
  `NumFrac.nf_rbit_clz` (the nibble mask after the point), `NumFrac.nf_load_pow10`.
-/
