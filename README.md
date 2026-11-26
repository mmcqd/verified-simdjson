# verified-simdjson

Formally verified, hand-tuned AArch64 `simdjson`-style JSON parser, proved directly over
assembled machine code using DeepMind's [`arm64-semantics`](third_party/arm64-semantics) in
Lean 4: two kernels developed and benchmarked on Apple Silicon, and a static Linux executable
around them with an end-to-end theorem.

## Pipeline

1. **Write AArch64 assembly** in `asm/*.S` (targeting Apple Silicon NEON / `PMULL` / `TBL` / `EOR3`, preserving `x18`).
2. **Assemble & benchmark natively on macOS** with `clang -arch arm64 -mcpu=native` (`make smoke`).
3. **Extract exact `.text` machine code** from the Mach-O `.o` (verifying 0 relocations) into `SimdJson/Generated/*.lean` (`make extract`).
4. **Prove correctness in Lean 4** against `Arm64.Trusted.ISA` (`make lean`).

## What is proved

### The main theorem

`exe/simdjson` parses JSON correctly (`SimdJson/Main.lean`):

```lean
theorem simdjson_parses_json (text : List UInt8) (short : text.length < 2 ^ 31) :
    let run := EveryRun (stdin := text) (memory := 25 * text.length + 2 ^ 21)
    (∀ value, IsJson text value → run (WritesTape value)) ∧
    ((¬ ∃ value, IsJson text value) → run Rejects)
```

Take any text shorter than 2 GiB and run the executable on it with 25 bytes of memory per byte
of text, plus 2 MiB. If the text is JSON with value `value`, the run writes the tape of `value`; if it is
not, the run rejects it. The four definitions are in the same file:

* `IsJson text value`: `text` is a JSON text by the grammar of RFC 8259, and `value` is what it
  denotes, as `simdjson::dom` holds values (a text with an integer outside `[-2^63, 2^64)`, or a
  number that rounds to an infinity, has no value in this sense and is rejected);
* `EveryRun stdin memory ending`: whenever Linux starts the file in any valid way with that
  standard input and at least that much memory, the process terminates normally, writes nothing
  to standard error, and its exit status and standard output are as `ending` says;
* `WritesTape value`: exit status `0`, and standard output is a `simdjson::dom` tape that
  decodes to `value`;
* `Rejects`: exit status `1`, and nothing on standard output.

With it: `simdjson_round_trip` (print any well-formed value as JSON, run the executable on the
text, and it writes the tape of that value) and `simdjson_refuses_long_text` (2 GiB or more: exit
status `2`).

### The executable, in full

`exe/simdjson` is a static Linux AArch64 program: both kernels, their tables and about 130
instructions around them (`asm/simdjson.S`, built by `make exe`). It reads a text from standard
input and writes the parsed value to standard output as a `simdjson::dom` tape. The theorems are
about the bytes of that file, as Linux loads and runs them (`SimdJson/Exe/Theorems.lean`):

| Theorem | Says |
|---|---|
| `SimdJson.Exe.exe_parses_json` | **Given enough memory, the executable parses JSON.** For every valid way of starting it, any bytes on standard input, and at least `memoryNeeded n` bytes of memory for an input of `n` bytes (25 bytes per input byte and 2 MiB), the process terminates normally, writes nothing to standard error, and gives the right `Answer`. |
| `SimdJson.Exe.exe_parses_json_or_stops` | The same without the assumption about memory: it gives the right answer, or stops because the system refused it memory, which requires that fewer than `memoryNeeded n` bytes were available. It never gives a wrong answer. |
| `SimdJson.Exe.round_trip` | Print any well-formed value as JSON (`printJson`), run the executable on the text with enough memory: it exits `0` and its output decodes to that value. |

The right `Answer` (`SimdJson/Exe/Headline.lean`) is one of four cases:

| Input | Exit status | Standard output |
|---|---|---|
| a JSON text (RFC 8259) whose value `simdjson::dom` can represent | `0` | decodes to the value (`decodeOutput`) |
| a JSON text with a number out of range (an integer outside `[-2^63, 2^64)`, or a non-integer that rounds to an infinity) | `1` | nothing |
| not a JSON text | `1` | nothing |
| 2 GiB or longer | `2` | nothing |

"JSON text" is `JsonGrammar` (`SimdJson/Spec/Grammar.lean`): a relation with one rule per
production of RFC 8259's grammar, and UTF-8 as "the encoding of a sequence of Unicode scalar
values". No parser is part of the specification. Three more theorems are there so that less has
to be taken on trust:

| Theorem | Says |
|---|---|
| `SimdJson.Exe.grammar_iff`, `grammar_unique` | The executable reference parser `parseJson`, which the machine-code proofs use, accepts exactly the texts of the grammar, with the same value; a text denotes at most one value. |
| `SimdJson.Format.decimal_rounding`, `nearest_unique` | The number conversion `decimalToBinary64` returns the finite double nearest the exact value, ties to even, and refuses exactly the values that round to an infinity (`SimdJson/Spec/Binary64.lean` says what that means, over the rationals); the nearest double is unique. |
| `SimdJson.Exe.print_is_json` | The printer's output is a JSON text whose value is the value printed. |

**What has to be read** to know what the headline says: `Exe/Headline.lean` (`Answer`, the
statements), `Spec/Grammar.lean`, the types `Json` and `JsonNumber` and `utf8Encode` in
`Spec/Json.lean`, `toDom` and the tape's reading rule `decodeTape` in `Format/Tape.lean`,
`decodeOutput` and `memoryNeeded` in `Exe/Spec.lean`, and `elf` and `syscalls` in
`Exe/Statement.lean`.

**Limits.** Inputs must be shorter than 2 GiB. The output is the tape and the string buffer up
to the end of its last string (on the files we tried, the same bytes as `simdjson::dom`'s own
tape and string buffer); the theorem says what it decodes to, not what its bytes are. The program makes four system calls (`read`, `write`, `brk`,
`exit_group`), and the theorem is about the machine model's versions of them: `read` delivers
everything asked for up to the end of the input, and running out of memory is an outcome of
`brk`, not of touching a page.

**Tested as well as proved** (`make exe-check`, `scripts/spec/ExeCheck.lean`,
`scripts/spec/PrintCheck.lean`; needs Docker): 11,718 corpus inputs against reference tapes and
against the Lean specification, 3,000 printed values round-tripped, a 468 MB document, and the
2 GiB boundary.

### The kernels

The executable's theorem rests on three theorems about the instruction words extracted from the
assembled `asm/stage1.S` and `asm/stage2.S`, loaded at any address:

| Theorem | File | Says |
|---|---|---|
| `SimdJson.Stage1.stage1_correct` | `SimdJson/Proofs/Stage1Correct.lean` | Stage 1 returns `-2` for invalid UTF-8, `-1` for a text ending inside a string, otherwise the number of structural indices; the output array holds the reference indices and the bitmap the backslash masks. |
| `SimdJson.Stage2.stage2_correct` | `SimdJson/Proofs/Stage2Correct.lean` | On Stage 1's output, Stage 2 returns the number of tape words, and the tape decodes to `(parseJson input).bind toDom`: the value the RFC 8259 reference parser gives the text, as `simdjson::dom` represents it. It returns `-1` exactly when there is no such value. |
| `SimdJson.Pipeline.pipeline`, `stage1_rejects` | `SimdJson/Proofs/Stage2Correct.lean`, `Stage1Rejects.lean` | The memory Stage 1 hands back, plus what only Stage 2 needs, is Stage 2's precondition; and a text Stage 1 rejects is not JSON. |

All three also say the function touches no memory outside its contract and restores the
callee-saved registers. The statements are in `Stage1Correct.lean`, `Stage2Statement.lean` and
`PipelineStatement.lean`. Their preconditions (input shorter than 2 GiB and, for Stage 1, in
writable memory; 64 readable bytes after it; buffer sizes; an aligned stack) are established by
the executable's own code, which is part of what `exe_parses_json` proves. The C code in this
repository that calls the kernels (`include/verified_simdjson.h`, the benchmarks) is not
verified.

### Trust base

Lean's kernel; the axioms `propext`, `Classical.choice`, `Quot.sound` and the certificate axioms
of `bv_decide` (571 of them under the executable's theorems, none under the grammar, rounding
and printer theorems); and the machine model in `third_party/arm64-semantics`: the AArch64
instruction semantics, the ELF loader and initial process state, and the four system calls.
There is no `sorry`, no `axiom` declaration and no `native_decide`. That `SimdJson.Exe.elf` is
the file `exe/simdjson` is checked by SHA-256 when the proofs are compiled and again by
`scripts/spec/ExeCheck.lean`.

**To check**: `lake build` (about four and a half minutes from scratch on a 12-core machine; needs `sha256sum`), then
`#print axioms SimdJson.Exe.exe_parses_json`.

Defects and gaps found along the way, in the kernels and in earlier versions of the statements,
are recorded in [`VERIFICATION_FINDINGS.md`](VERIFICATION_FINDINGS.md).

## Roadmap

- **Milestone 0 (done):** Native Mach-O `.text` extraction + verified `PMULL` 64-bit `prefixXor` smoke test.
- **Milestone 1 (done):** Verified Stage 1, `asm/stage1.S` (`simdjson_stage1_lut`): 64-byte NEON structural indexer (structural characters, opening and closing quotes, scalar starts), RFC 3629 UTF-8 validation, per-block backslash bitmap.
- **Milestone 2 (done):** Verified Stage 2, `asm/stage2.S` (`simdjson_stage2`): RFC 8259 grammar, string unescaping, integer and floating-point number parsing (Clinger, Eisel–Lemire, exact big-integer fallback), `simdjson::dom`-compatible tape. Proved through an executable model (`SimdJson/Model/`): the machine code computes the model, and the model computes the reference parser's value.
- **Milestone 3 (done):** The two stages together (`SimdJson.Pipeline.pipeline`).

- **Milestone 4 (done):** One executable, `exe/simdjson`, proved end to end against a declarative RFC 8259 grammar (`SimdJson.Exe.exe_parses_json`), with a print-then-parse round trip.

`asm/stage1.S` and `asm/stage2.S` are the only kernel sources. The speed lab (`scripts/s2lab.sh`, `scripts/exp2/ab.sh`, `bench/exp2/`) links generated copies of them under their historical names (`s1x`, `k3`).
