# Stage 1B (flatten) proof generators

The three symbolic-execution proofs in `SimdJson/Proofs/FlattenAsm.lean` are generated text.
These scripts regenerate them, so a change to the instruction sequence of Stage 1B is a
change to a script, not 600 hand-edited lines.

| file | generates | block of `asm/stage1.S` |
| --- | --- | --- |
| `gen_disp.py` | `stage1_flatten_spec` | `stage1b` (popcount, SWAR `≤ 4` dispatch), then either path |
| `gen_fast.py` | `stage1_flatten_fast_spec` | `flatten_fast` |
| `gen_dense.py` | `stage1_flatten_dense_spec` | `flatten_dense` |
| `common.py` | — | label loading, `pc` / `fetch` spellings, the `Stage1BPreserved` block |
| `regen.py` | — | driver: generates all three and splices them into `FlattenAsm.lean` |

Inputs: `SimdJson/Generated/Stage1Labels.lean` (label addresses; every pc the scripts emit is
`label + delta`) and `SimdJson/Proofs/FlattenAsm.lean` (spliced in place). Nothing else; no
scratch directory. Python 3, standard library only.

## Regenerating

From the repo root:

```sh
python3 scripts/flatten/regen.py --check        # is FlattenAsm.lean what the scripts produce?
python3 scripts/flatten/regen.py                # rewrite it in place
python3 scripts/flatten/regen.py --print fast   # one theorem to stdout (dense | fast | disp)
```

`regen.py` replaces exactly four regions of `FlattenAsm.lean`: the
`gen_decodes stage1Tree stage1 [...]` line, and each of the three theorems from its doc
comment to the last line of its proof. Everything else in the file is hand-written and left
alone. Then check the file:

```sh
R=$PWD; F=SimdJson/Proofs/FlattenAsm.lean
lean-beam --root $R update $F                   # prints the new version N
lean-beam --root $R sync $F +all-diagnostics
lean-beam --root $R todo $F N                   # remaining diagnostics
lean-beam --root $R save $F +all-diagnostics    # when clean
```

As of the last edit of this README, `regen.py --check` reports the file up to date: the
scripts reproduce the three checked-in proofs (statement, doc comment and body) and the
`gen_decodes` line byte for byte.

## When the code moves but Stage 1B's instructions do not

Regenerate `Stage1Labels.lean`, then either run `regen.py` (the scripts read the new label
addresses) or `scripts/renumber_offsets.py`; both give the same text for these proofs. The
emitted offsets only use the spellings `renumber_offsets.py` understands
(`base + 0xNNN#64`, `stage1_decode_0xNNN`, the `gen_decodes` ranges).

## When the instruction sequence changes

Each generator starts with a layout comment and the constants derived from it; a proof is a
walk over that layout. An instruction is handled in one of two ways:

* **symbolic** — run by `wp_sym_steps n`. Its fetch fact must be in the context first:
  `have hf_NNN := stage1_fetch base stage1_decode_0xNNN` (`common.have_fetch`).
* **by a step lemma** (`step_lut_ldr`, `step_lut_ldp`, `step_add4s`, `step_out_str`,
  `step_out_stp`, `step_mov16b`, `step_movi4s_8`, `step_fmov_d_x`, `step_cnt8b`,
  `step_fmov_x_d` in `FlattenAsm.lean`) — one `refine step_… (pc' := <next pc>) … (<fetch>) …`
  line, used for the NEON / LUT / output-buffer instructions `wp_sym_steps` does not model.

What to edit:

* `gen_fast.py`: `SYM_A`, `SYM_B`, `SYM_C` are `(first offset, instruction count)` of the
  three symbolic runs; `LDR`, `ADD`, `STR` are the first offsets of the 8-instruction
  `ldr q` / `add .4s` / `str q` runs. Inserting or removing a scalar instruction means
  changing a count and the deltas after it. `SYM_C[0]` is also the end of the first
  `gen_decodes` range.
* `gen_dense.py`: `GROUP0` (first per-byte group), `GROUP` (bytes per group) and the deltas
  inside a group (`+8` ldp, `+0xc` / `+0x10` add, `+0x14` stp, `+0x20` add, the symbolic
  ones in `ints`); the `wp_sym_steps` counts between them. `LAST` (the `b flatten_done`) is
  the end of the second `gen_decodes` range.
* `gen_disp.py`: the three step-lemma lines and `NSYM`. The branch is split by `SepWP.ite`;
  the two arms call the dense / fast specs, whose hypotheses are discharged positionally —
  if a spec gains or loses a hypothesis, fix the argument list there.
* A new *kind* of instruction needs a new `step_…` lemma in `FlattenAsm.lean` (hand-written)
  before a generator can use it.
* If registers are used differently, update the hypothesis maps passed to
  `common.pres_block` (which entry-state hypothesis gives the value of a register that
  `Stage1BPreserved` lists and the block overwrites and restores), and `GPRS` / `VREGS` if
  `Stage1BPreserved` itself changes.
* Theorem statements live in each generator's `HEADER`. Entry and exit pcs are label names
  (`base + Stage1Labels.flatten_fast`, …), never literals.

Debugging a broken proof: the body functions take `trace_at=` / `stop=` / `trace=`
arguments that cut the proof short with `trace_state; sorry`, e.g.

```sh
cd scripts/flatten && python3 -c "import gen_fast; print(gen_fast.theorem(trace_at='b'))"
```

Paste that over the theorem, `update` + `sync`, read the traced state (or use
`lean-beam … goals after <file> <version> <line> <col>`), and never leave the `sorry` in.
