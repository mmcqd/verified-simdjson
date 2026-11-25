import SimdJson.Proofs.Big.Defs
import SimdJson.Proofs.Big.Zero
import SimdJson.Proofs.Big.Cmp
import SimdJson.Proofs.Big.Shr
import SimdJson.Proofs.Big.Sub
import SimdJson.Proofs.Big.MulAdd
import SimdJson.Proofs.Big.MulPow5
import SimdJson.Proofs.Big.Shl

/-!
# The big-integer leaf routines of `.Lfloat_exact_fallback`

Specifications (continuation / `SepWP` form) of the leaf routines on 44-word (2,816-bit)
little-endian integers, `bigVal f = Σ_{i<44} (f i).toNat · 2^(64 i)` (`Big/Defs.lean`):

| routine           | lemma                | file          |
|-------------------|----------------------|---------------|
| `.Lbig_zero`      | `big_zero_spec`      | `Big/Zero`    |
| `.Lbig_copy`      | `big_copy_spec`      | `Big/Zero`    |
| `.Lbig_cmp`       | `big_cmp_spec`       | `Big/Cmp`     |
| `.Lbig_bitlen`    | `big_bitlen_spec`    | `Big/Cmp`     |
| `.Lbig_shr1`      | `big_shr1_spec`      | `Big/Shr`     |
| `.Lbig_sub`       | `big_sub_spec`       | `Big/Sub`     |
| `.Lbig_mul_add`   | `big_mul_add_spec`   | `Big/MulAdd`  |
| `.Lbig_mul_pow5`  | `big_mul_pow5_spec`  | `Big/MulPow5` |
| `.Lbig_shl`       | `big_shl_spec`       | `Big/Shl` (+ `ShlWord`, `ShlBit`, `ShlVal`) |

Applying one after a `bl`: at `bl .Lbig_xxx` (pc `p`) use `step_bl` (from `Stage2StrHandlers`)
to reach the state `s := (s₀.writeReg64 .x30 (p + 4)).setPC (p + o)`; its `pc` is
`base + Stage2Labels.big_xxx` and `s.readReg64 .x30 = p + 4`, so the lemma's `hnext` continues
at the instruction after the `bl` with the routine's `Keeps` relative to `s` (which differs from
`s₀` only in `x30` and `pc`). Frame the rest of memory into `R`.
-/
