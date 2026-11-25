# verified-simdjson

Formally verified, hand-tuned AArch64 `simdjson`-style JSON scanner/parser for Apple Silicon,
proved directly over assembled Mach-O machine code using DeepMind's [`arm64-semantics`](third_party/arm64-semantics) in Lean 4.

## Pipeline

1. **Write AArch64 assembly** in `asm/*.S` (targeting Apple Silicon NEON / `PMULL` / `TBL` / `EOR3`, preserving `x18`).
2. **Assemble & benchmark natively on macOS** with `clang -arch arm64 -mcpu=native` (`make smoke`).
3. **Extract exact `.text` machine code** from the Mach-O `.o` (verifying 0 relocations) into `SimdJson/Generated/*.lean` (`make extract`).
4. **Prove correctness in Lean 4** against `Arm64.Trusted.ISA` (`make lean`).

## What is proved

Three theorems, about the instruction words extracted from the assembled `asm/stage1.S` and
`asm/stage2.S`, loaded at any address:

| Theorem | File | Says |
|---|---|---|
| `SimdJson.Stage1.stage1_correct` | `SimdJson/Proofs/Stage1Correct.lean` | Stage 1 returns `-2` for invalid UTF-8, `-1` for a text ending inside a string, otherwise the number of structural indices; the output array holds the reference indices and the bitmap the backslash masks. |
| `SimdJson.Stage2.stage2_correct` | `SimdJson/Proofs/Stage2Correct.lean` | On Stage 1's output, Stage 2 returns the number of tape words, and the tape decodes to `(parseJson input).bind toDom`: the value the RFC 8259 reference parser gives the text, as `simdjson::dom` represents it. It returns `-1` exactly when there is no such value. |
| `SimdJson.Pipeline.pipeline`, `stage1_rejects` | `SimdJson/Proofs/Stage2Correct.lean`, `Stage1Rejects.lean` | The memory Stage 1 hands back, plus what only Stage 2 needs, is Stage 2's precondition; and a text Stage 1 rejects is not JSON. |

All three also say the function touches no memory outside its contract and restores the
callee-saved registers. The statements to read are `Stage1Correct.lean`, `Stage2Statement.lean`
and `PipelineStatement.lean`, with the specifications they refer to: `SimdJson/Spec/Json.lean`
(`parseJson`), `SimdJson/Spec/Stage1.lean`, `SimdJson/Format/Tape.lean` (the tape and its reading
rule), `SimdJson/Format/Stage2Tables.lean` (the table block).

**Preconditions**, in full in those files: the input is shorter than 2 GiB and (for Stage 1)
in writable memory; 64 readable bytes follow it and it ends at least 128 bytes before the top of
the address space; the buffers have the stated sizes; the stack pointer is 16-byte aligned.

**Trust base**: Lean's kernel; the axioms `propext`, `Classical.choice`, `Quot.sound` and the
certificate axioms of `bv_decide`; the ISA model in `third_party/arm64-semantics`; and the
extraction of the instruction words from the object files. There is no `sorry`, no `axiom`
declaration and no `native_decide`.

**To check**: `lake build` (about five minutes from scratch), then
`#print axioms SimdJson.Stage2.stage2_correct`.

The calling code that runs one kernel after the other is C and is not verified. Defects and gaps
found along the way, in the kernels and in earlier versions of the statements, are recorded in
[`VERIFICATION_FINDINGS.md`](VERIFICATION_FINDINGS.md).

## Roadmap

- **Milestone 0 (done):** Native Mach-O `.text` extraction + verified `PMULL` 64-bit `prefixXor` smoke test.
- **Milestone 1 (done):** Verified Stage 1, `asm/stage1.S` (`simdjson_stage1_lut`): 64-byte NEON structural indexer (structural characters, opening and closing quotes, scalar starts), RFC 3629 UTF-8 validation, per-block backslash bitmap.
- **Milestone 2 (done):** Verified Stage 2, `asm/stage2.S` (`simdjson_stage2`): RFC 8259 grammar, string unescaping, integer and floating-point number parsing (Clinger, Eisel–Lemire, exact big-integer fallback), `simdjson::dom`-compatible tape. Proved through an executable model (`SimdJson/Model/`): the machine code computes the model, and the model computes the reference parser's value.
- **Milestone 3 (done):** The two stages together (`SimdJson.Pipeline.pipeline`).

`asm/stage1.S` and `asm/stage2.S` are the only kernel sources. The speed lab (`scripts/s2lab.sh`, `scripts/exp2/ab.sh`, `bench/exp2/`) links generated copies of them under their historical names (`s1x`, `k3`).
