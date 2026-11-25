# Stage 1B (flatten) proof generators

The ten symbolic-execution proofs in `SimdJson/Proofs/FlattenAsm.lean` (four LUT-flatten sites
of the 3-mode + 4-slot-ring kernel in `asm/stage1.S`) are generated text. These scripts
regenerate them, so a change to an instruction sequence is a change to a script, not thousands
of hand-edited lines.

| site (`common.SITES` key) | exported theorem | helper theorems | entry → exit |
| --- | --- | --- | --- |
| `nobs` | `nobs_flatten_spec` | `nobs_flatten_fast_spec`, `nobs_flatten_dense_spec` | `nobs_flatten_fast - 0x30` → `nobs_flatten_done` |
| `bs` | `bs_flatten_spec` | `bs_flatten_fast_spec`, `bs_flatten_dense_spec` | `bs_flatten_done - 0xf4` → `bs_flatten_done` |
| `utf8` | `utf8_flatten_gt8_spec` | `utf8_flatten_fast_spec`, `utf8_flatten_dense_spec` | `utf8_flatten_gt8` → `utf8_nobs_done` |
| `drain` | `drain_dense_spec` | — | `drain_loop + 0xc` → `drain_loop + 0x140` |

| file | role |
| --- | --- |
| `common.py` | label loading, `pc` / `fetch` spellings, `SITES` (per-site addresses, names, preservation predicate), `PRES_SPECS` + `pres_block` |
| `gen_dense.py` | the dense (interleaved 8 KB LUT, 8 per-byte groups) proof; all four sites |
| `gen_fast.py` | the fast (`≤ 4` set bits per byte) proof; `nobs`, `bs`, `utf8` |
| `gen_disp.py` | the dispatcher: popcount / `≤ 4` test, then the fast or dense spec; `nobs`, `bs`, `utf8` |
| `regen.py` | driver: generates everything and splices it into `FlattenAsm.lean` |

Inputs: `SimdJson/Generated/Stage1Labels.lean` (label addresses; every address the scripts emit
is `label + delta`) and `SimdJson/Proofs/FlattenAsm.lean` (spliced in place). Nothing else; no
scratch directory. Python 3, standard library only.

## Regenerating

From the repo root:

```sh
python3 scripts/flatten/regen.py --check            # is FlattenAsm.lean what the scripts produce?
python3 scripts/flatten/regen.py                    # rewrite it in place
python3 scripts/flatten/regen.py --print nobs_fast  # one theorem to stdout
```

`--print` targets: `nobs_dense`, `nobs_fast`, `nobs`, `bs_dense`, `bs_fast`, `bs`,
`utf8_dense`, `utf8_fast`, `utf8`, `drain`.

`regen.py` replaces exactly two marked regions of `FlattenAsm.lean`:

* `/- BEGIN GENERATED DECODES -/ … /- END GENERATED DECODES -/` — four `gen_decodes` lines,
  one per site, with ranges covering only the instructions that site's proofs fetch;
* `/- BEGIN GENERATED FLATTEN SPECS -/ … /- END GENERATED FLATTEN SPECS -/` — the ten theorems.

Everything else in the file (definitions, step lemmas, `FlattenPost`, the `…Preserved`
predicates) is hand-written and left alone. Then check the file with the shared `lean-beam`
session:

```sh
R=$PWD; F=SimdJson/Proofs/FlattenAsm.lean
lean-beam --root $R update $F
lean-beam --root $R sync $F --max-wait 150     # full file takes ~30 s
lean-beam --root $R save $F                    # when 0 errors
```

## When the code moves but the flatten instructions do not

Regenerate `Stage1Labels.lean` and run `regen.py`: all addresses are recomputed from the
labels. The label-relative deltas for the unlabelled entry points are in
`common.build_sites` (`nobs_disp`, `bs_fast`, `bs_disp`, `utf8_fast`, `drain_dense`,
`drain_exit`).

## When an instruction sequence changes

Each generator starts with a layout comment; a proof is a walk over that layout. An
instruction is handled in one of two ways:

* **symbolic** — run by `wp_sym_steps n`. Its fetch fact must be in the context first:
  `have hf_NNN := stage1_fetch base stage1_decode_0xNNN` (`common.have_fetch`).
* **by a step lemma** (`step_lut_ldr`, `step_lut_ldp`, `step_add4s`, `step_out_str`,
  `step_out_stp`, `step_mov16b`, `step_movi4s_8`, `step_fmov_d_x`, `step_cnt8b`,
  `step_fmov_x_d`, `step_dup4s_val` in `FlattenAsm.lean`) — one
  `refine step_… (pc' := <next pc>) … (<fetch>) …` line, used for the NEON / LUT /
  output-buffer instructions `wp_sym_steps` does not model.

What to edit:

* `gen_fast.py`: `layout()` returns the three symbolic runs as `(first address, count)` and
  the first addresses of the 8-instruction `ldr q` / `add .4s` / `str q` runs, in two
  variants (`precomputed_prefix=True` is the `utf8` site, where `x17` / `x15` already hold
  the prefix sums and the block ends with a branch).
* `gen_dense.py`: `GROUP` (bytes per per-byte group) and the deltas inside a group;
  `has_cnt` (the `drain` site's leading `fmov / cnt.8b / fmov`) and `has_branch` (the
  trailing `b …_done`, absent at `drain`). `last_addr` is the end of the site's
  `gen_decodes` range.
* `gen_disp.py`: site `mode` is `swar9` (`nobs`, `bs`: 9-instruction SWAR popcount, then the
  `≤ 4` test) or `utf8_gt8` (`dup.4s` of `w26` / `w26 + 32` into `v14` / `v15`, then the test
  on the already-computed `x11`). The branch is split by `SepWP.ite`; the two arms call the
  dense / fast specs, whose hypotheses are discharged positionally — if a spec gains or loses
  a hypothesis, fix the argument list there.
* A new *kind* of instruction needs a new `step_…` lemma in `FlattenAsm.lean` (hand-written)
  before a generator can use it.
* If a preservation predicate changes, update `common.PRES_SPECS` (register lists in the
  exact order of the predicate's conjuncts) and the hypothesis maps passed to
  `common.pres_block` (which entry-state hypothesis gives the value of a listed register
  that the block overwrites and restores).
* Theorem statements live in each generator's `header`.

Debugging a broken proof: `gen_fast.theorem(site, trace_at=…)`,
`gen_dense.theorem(site, stop=…, trace=…)` and `gen_disp.theorem(site, trace=…)` cut the
proof short with `trace_state; sorry`, e.g.

```sh
cd scripts/flatten && python3 -c "import common, gen_fast; print(gen_fast.theorem(common.SITES['nobs'], trace_at='b'))"
```

Paste that over the theorem, `update` + `sync`, read the traced state (or use
`lean-beam … goals after <file> <version> <line> <col>`), and never leave the `sorry` in.
