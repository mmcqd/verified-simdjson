# verified-simdjson

A formally verified, hand-tuned AArch64 `simdjson`-style JSON parser, proved end-to-end directly
over assembled machine code in Lean 4 against Google DeepMind's unmodified
[`arm64-semantics`](third_party/arm64-semantics) (`google-deepmind/code-verification` commit
`b0f729a`).

- **Verified binary:** [`exe/simdjson`](exe/simdjson) — a 61 KiB, libc-free static Linux AArch64
  ELF binary proved from raw ELF bytes against a declarative RFC 8259 grammar and exact IEEE-754
  rounding, with zero `sorry`, zero custom axioms, and zero `native_decide` (relying on Lean's
  standard axioms plus 571 `bv_decide` LRAT certificate axioms). Supports arbitrary nesting depth
  (up to 2 GiB input) with 2,480 bytes of stack by storing container back-links in the tape.
- **Preliminary Apple M4 benchmarks:** On the single Apple M4 machine where the kernels were tuned,
  the verified Stage 1 + Stage 2 kernels average **5.02 GB/s** in-process natively on macOS vs.
  **3.14 GB/s** for `simdjson::dom` (**1.60×** geomean on the same flat-tape output; **1.53×** vs.
  the fastest of `simdjson::dom`, `yyjson`, and `sonic-cpp` across 12 files, via an unverified C++
  harness). Inside a Linux AArch64 VM on the same M4, [`exe/simdjson`](exe/simdjson) runs
  **1.12×–1.72×** faster than `simdjson::dom` writing the identical tape to `/dev/shm`
  (**1.12×–1.25×** on 65–67 MB files where process startup is negligible). Not yet benchmarked on
  bare-metal Linux or other AArch64 CPUs; trades a larger **25× input** virtual memory budget.
- **Found real bugs fuzzing missed:** Formal verification uncovered an out-of-bounds read/write on
  truncated inputs with adversarial padding (`S2-2`), a 19-digit exponent accumulator wrap (`S2-1`),
  and a 2 GiB input-size boundary defect (`S1-1`) — all documented in
  [`VERIFICATION_FINDINGS.md`](VERIFICATION_FINDINGS.md).

---

## Main theorems

[`SimdJson/Main.lean`](SimdJson/Main.lean) states the top-level correctness theorems directly over
the bytes of [`exe/simdjson`](exe/simdjson) (pinned at compile time by SHA-256):

```lean
theorem simdjson_accepts_json (text : List UInt8) (json : Json) (value : DomValue)
    (short : text.length < 2 ^ 31)
    (grammar : JsonGrammar text json)
    (dom : toDom json = some value) :
    ExeRunsTo (stdin := text) (memory := 25 * text.length + 2 ^ 21)
      (exitCode := 0) (fun stdout => Exe.decodeOutput stdout = some value)

theorem simdjson_rejects_invalid (text : List UInt8)
    (short : text.length < 2 ^ 31)
    (invalid : ¬ ∃ json value, JsonGrammar text json ∧ toDom json = some value) :
    ExeRunsTo (stdin := text) (memory := 25 * text.length + 2 ^ 21)
      (exitCode := 1) (fun stdout => stdout.size = 0)
```

For any byte sequence shorter than 2 GiB and any valid Linux process startup with at least
`25 * len + 2 MiB` of memory available (`ExeRunsTo` guarantees termination with no crash, signal,
or `stderr` output):

* If `text` parses under the declarative RFC 8259 grammar (`JsonGrammar`) to a `json` value whose
  numbers `simdjson::dom` can represent (`toDom json = some value`), the process exits with status
  `0` and writes a well-formed `simdjson::dom` tape on `stdout` that `Exe.decodeOutput` decodes to
  `value`.
* Otherwise (invalid JSON, or valid JSON containing an integer outside `[-2^63, 2^64)` or a float
  rounding to ∞), the process exits with status `1` and writes nothing to `stdout`.

Companion theorems in [`SimdJson/Main.lean`](SimdJson/Main.lean) and
[`SimdJson/Exe/Theorems.lean`](SimdJson/Exe/Theorems.lean):

| Theorem | What it proves |
|---|---|
| `SimdJson.simdjson_refuses_long_text` | Inputs of 2 GiB or more exit with status `2` and empty `stdout` (given 2 GiB + 1 MiB memory). |
| `SimdJson.simdjson_round_trip` | Printing any well-formed `DomValue` (`printJson`) and running `exe/simdjson` produces a tape that decodes back to that exact value. |
| `SimdJson.Exe.exe_parses_json_or_stops` | Without any memory assumption, the executable either answers correctly or stops for OOM (only when `< memoryNeeded n` bytes were available). It never returns a wrong answer. |
| `SimdJson.Exe.exe_correct_standard` | Same theorem under `arm64-semantics`'s full modeled Linux syscall table (the binary only invokes `read`, `write`, `brk`, `exit_group`). |
| `SimdJson.Exe.valid_start_exists` | Non-vacuity: for every `stdin`, a valid Linux `ProcessInputs` with `memoryNeeded` bytes exists. |
| `SimdJson.Exe.grammar_iff`, `grammar_unique` | The internal reference parser `parseJson` accepts exactly the declarative RFC 8259 grammar `JsonGrammar`, with a unique value per text. |
| `SimdJson.Format.decimal_rounding`, `nearest_unique` | `decimalToBinary64` is the unique exact rational IEEE-754 `roundTiesToEven` function (and returns `none` iff the magnitude rounds to ∞). |

---

## Verify it yourself

Requires Lean `v4.34.0` (fetched automatically via [`lean-toolchain`](lean-toolchain) if `elan` is
installed). No external network downloads are needed for Lean dependencies
(`third_party/arm64-semantics` is vendored in-repo):

```sh
# 1. Confirm exe/simdjson matches the SHA-256 pinned in SimdJson/Exe/Statement.lean
shasum -a 256 exe/simdjson
# 61bb28e4a40bd778bca34697cb0447c943c41dc66c424f4f2133bb64d86b8caf  exe/simdjson

# 2. Build and check all proofs (~4.5 min from scratch on a 12-core machine)
lake build

# 3. Audit axioms on the headline theorems
lake env lean --stdin << 'EOF'
import SimdJson.Main
#print axioms SimdJson.simdjson_accepts_json
#print axioms SimdJson.simdjson_rejects_invalid
#print axioms SimdJson.Exe.valid_start_exists
#print axioms SimdJson.Exe.grammar_iff
#print axioms SimdJson.Format.decimal_rounding
EOF
```

Expected axiom output:
- `valid_start_exists`, `grammar_iff`, `grammar_unique`, `print_is_json`, `decimal_rounding`,
  `nearest_unique`: **`[propext, Classical.choice, Quot.sound]`** only.
- `simdjson_accepts_json`, `simdjson_rejects_invalid`, `simdjson_refuses_long_text`,
  `simdjson_round_trip`, `exe_parses_json`, `exe_parses_json_or_stops`, `exe_correct_standard`:
  **`[propext, Classical.choice, Quot.sound]`** plus **571 `._native.bv_decide.ax_*`** LRAT
  certificate axioms, and nothing else.

---

## Preliminary benchmarks (Apple M4 only)

All numbers below were measured on **a single Apple M4 machine** across 12 standard `simdjson`
benchmark files (65 KB to 67 MB) against **`simdjson 5.3.0`** (`b26f71a`), **`yyjson 0.13.0`**
(`be9bd74`), and **`sonic-cpp`** (`3ecbef2`). The kernels were tuned specifically for Apple M4 and
have **not** been benchmarked on bare-metal Linux or other AArch64 microarchitectures (e.g., AWS
Graviton / Neoverse), where `TBL`/`PMULL`/`EOR3` throughput and memory behavior differ.

Important methodology notes before reading the tables:
- **Output representation & `ondemand`:** `verified-simdjson` and `simdjson::dom` produce the exact
  same **flat append-only tape** (`uint64_t[]` + string buffer). `yyjson` and `sonic-cpp` build
  navigable **pointer/tree DOMs** and are included as reference baselines rather than identical
  output structures. `simdjson::ondemand` (lazy streaming) is not benchmarked.
- **Memory footprint tradeoff:** `verified-simdjson` reserves **`25 × len + 2 MiB`** of buffer
  space (16× tape, 4× index array, 3× string buffer, 1× input, ~1/8× bitmap — ~1.6 GB virtual space
  for a 65 MB input), compared to ~2–4× for `simdjson::dom` and ~1–2× for `yyjson` in-situ. In the
  in-process benchmark, all buffers are allocated and zero-touched outside the timed region; in
  `exe/simdjson`, Linux demand-pages `brk` lazily (so only touched pages fault, ~11.8k minor faults
  on 65 MB, but `vm.overcommit_memory=2` or tight memory limits will reject `brk` earlier).
- **In-process vs. whole-process:**
  - **In-process (native macOS & Linux VM):** times the **proved Stage 1 and Stage 2 kernels**
    (`stage1_correct`, `stage2_correct`, `Pipeline.pipeline`) from an **unverified** C++ harness
    ([`bench/exe/inproc_bench.cpp`](bench/exe/inproc_bench.cpp)), with warm reused buffers and
    caller preconditions (`< 2 GiB`, buffer sizes, 64-byte padding, initialized tables) assumed
    outside the timer (whereas `simdjson::dom::parser::parse()` checks capacity/padding/depth
    inside the call). Does not include `.Lexe_used`.
  - **Whole-process (Linux VM only):** times the **proved static Linux executable**
    [`exe/simdjson`](exe/simdjson) end-to-end inside an OrbStack Linux AArch64 VM on the M4
    (cannot run natively on macOS), against static Linux builds of the competitors compiled with
    `-mcpu=apple-m4` in the same VM.

To reproduce the benchmarks on a fresh clone (requires Docker for the Linux VM runs):
```sh
make bench-deps bench-image
make inproc-bench   # or: make exe-bench
```

### In-process kernel throughput (Apple M4, native macOS, warm buffers, median GB/s — higher is better)

Unverified harness calling the proved kernels; built with Apple clang 17.0.0
(`-arch arm64 -mcpu=native -O3 -DNDEBUG`, [`scripts/inproc_bench.py`](scripts/inproc_bench.py)):

| File | Size | `verified` (S1+S2) | Stage 1 only | `simdjson::dom` | `yyjson` (in-situ) | `sonic-cpp` | vs. `simdjson` | vs. best other |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `canada.json` | 2.25 MB | **2.81** | 14.85 | 1.78 | 2.05 | 1.34 | 1.58× | **1.37×** |
| `citm_catalog.json` | 1.73 MB | **8.06** | 14.88 | 5.57 | 5.27 | 2.85 | 1.45× | **1.45×** |
| `github_events.json` | 0.07 MB | **7.63** | 14.08 | 5.48 | 5.11 | 2.63 | 1.39× | **1.39×** |
| `gsoc-2018.json` | 3.33 MB | **7.74** | 11.87 | 5.16 | 5.01 | 5.08 | 1.50× | **1.50×** |
| `marine_ik.json` | 2.98 MB | **3.50** | 13.45 | 1.75 | 1.94 | 1.29 | 2.00× | **1.80×** |
| `mesh.json` | 0.72 MB | **3.70** | 14.75 | 1.72 | 1.83 | 1.24 | 2.15× | **2.03×** |
| `numbers.json` | 0.15 MB | **4.27** | 15.01 | 1.95 | 2.21 | 1.53 | 2.19× | **1.93×** |
| `random.json` | 0.51 MB | **4.34** | 8.29 | 3.18 | 2.31 | 2.02 | 1.37× | **1.37×** |
| `twitter.json` | 0.63 MB | **6.73** | 11.68 | 4.94 | 5.02 | 2.49 | 1.36× | **1.34×** |
| `update-center.json` | 0.53 MB | **6.71** | 13.92 | 4.48 | 3.57 | 2.42 | 1.50× | **1.50×** |
| `zz_big_canada64M.json` | 65.28 MB | **2.80** | 14.66 | 1.78 | 2.04 | 1.33 | 1.57× | **1.37×** |
| `zz_big_twitter64M.json` | 66.94 MB | **6.32** | 11.03 | 4.39 | 3.36 | 2.45 | 1.44× | **1.44×** |
| **Geometric mean** | | **5.02** | **13.03** | **3.14** | **3.04** | **2.03** | **1.60×** | **1.53×** |

Running the same in-process harness inside the Linux AArch64 VM on the same M4 (`Debian clang 19.1.7
-mcpu=apple-m4 -O3 -DNDEBUG`) gives **4.74 GB/s** geometric mean (**1.55×** vs. `simdjson::dom`,
**1.48×** vs. best competitor, 1.27×–1.92× across all 12 files — ~5–6% VM overhead across all
parsers).

### Whole-process Linux binary (`exe/simdjson`, Linux AArch64 VM on Apple M4)

Whole-process median wall-clock time (ms, lower is better) inside the Linux VM (`aarch64
7.2.12-orbstack`, 4 KiB pages, `Debian clang 19.1.7 -mcpu=apple-m4 -O3 -static`,
[`scripts/exe_bench.py`](scripts/exe_bench.py)). On small files (65–150 KB), `exe/simdjson` also
benefits from skipping static glibc/C++ startup and teardown (~0.1 ms); on the 65–67 MB files
process startup is negligible.

#### 1. Writing identical tape output to a file (`/dev/shm`, median ms — lower is better)

Both programs read `stdin`, parse JSON, walk the tape to find the used string-buffer length, and
write the **byte-for-byte identical** `[nwords][nstr][tape][strbuf]` output to `/dev/shm`. Note
that `simdjson` does not ship a tape-serialization CLI: [`cli_simdjson_write.cpp`](bench/exe/cli_simdjson_write.cpp)
reads `simdjson::dom`'s internal `parser.doc.tape` / `string_buf` and uses a branched tape walk
matching `.Lexe_used` (~3.1 ms user time on `zz_big_canada64M.json` vs. ~4.2 ms for `.Lexe_used`):

| File | Input | `exe/simdjson` | `simdjson::dom` | Speedup |
|---|---:|---:|---:|---:|
| `canada.json` | 2.25 MB | **1.49 ms** | 1.91 ms | **1.28×** |
| `citm_catalog.json` | 1.73 MB | **0.63 ms** | 0.76 ms | **1.22×** |
| `github_events.json` | 0.07 MB | **0.11 ms** | 0.18 ms | **1.63×** |
| `gsoc-2018.json` | 3.33 MB | **1.27 ms** | 1.46 ms | **1.16×** |
| `marine_ik.json` | 2.98 MB | **2.09 ms** | 2.98 ms | **1.43×** |
| `mesh.json` | 0.72 MB | **0.56 ms** | 0.83 ms | **1.47×** |
| `numbers.json` | 0.15 MB | **0.14 ms** | 0.25 ms | **1.72×** |
| `random.json` | 0.51 MB | **0.42 ms** | 0.53 ms | **1.26×** |
| `twitter.json` | 0.63 MB | **0.36 ms** | 0.45 ms | **1.25×** |
| `update-center.json` | 0.53 MB | **0.36 ms** | 0.47 ms | **1.32×** |
| `zz_big_canada64M.json` | 65.28 MB | **46.98 ms** | 58.81 ms | **1.25×** |
| `zz_big_twitter64M.json` | 66.94 MB | **34.86 ms** | 38.94 ms | **1.12×** |

#### 2. Parse and exit (median ms — lower is better)

`exe/simdjson` runs `.Lexe_used` and writes its tape to `/dev/null`; `simdjson::dom`, `yyjson`
(in-situ), and `sonic-cpp` read `stdin`, parse into memory, and exit without writing `stdout`.
`readonly` is a minimal static C program that only reads `stdin` (showing the I/O + glibc startup
floor):

| File | Input | `readonly` | `exe/simdjson` | `simdjson::dom` | `yyjson` (in-situ) | `sonic-cpp` | vs. best other |
|---|---:|---:|---:|---:|---:|---:|---:|
| `canada.json` | 2.25 MB | 0.25 | **1.24** | 1.58 | 1.36 | 2.06 | **1.10×** |
| `citm_catalog.json` | 1.73 MB | 0.21 | **0.52** | 0.61 | 0.56 | 0.98 | **1.07×** |
| `github_events.json` | 0.07 MB | 0.11 | **0.10** | 0.17 | 0.13 | 0.18 | **1.22×** |
| `gsoc-2018.json` | 3.33 MB | 0.32 | **0.93** | 1.11 | 0.99 | 1.15 | **1.05×** |
| `marine_ik.json` | 2.98 MB | 0.32 | **1.59** | 2.33 | 1.95 | 2.94 | **1.23×** |
| `mesh.json` | 0.72 MB | 0.15 | **0.42** | 0.66 | 0.55 | 0.83 | **1.30×** |
| `numbers.json` | 0.15 MB | 0.10 | **0.13** | 0.22 | 0.17 | 0.26 | **1.36×** |
| `random.json` | 0.51 MB | 0.13 | **0.29** | 0.36 | 0.37 | 0.46 | **1.24×** |
| `twitter.json` | 0.63 MB | 0.13 | **0.26** | 0.33 | 0.27 | 0.46 | **1.04×** |
| `update-center.json` | 0.53 MB | 0.13 | **0.26** | 0.35 | 0.29 | 0.42 | **1.14×** |
| `zz_big_canada64M.json` | 65.28 MB | 4.78 | **35.67** | 45.49 | 38.72 | 59.29 | **1.09×** |
| `zz_big_twitter64M.json` | 66.94 MB | 5.53 | **23.59** | 25.55 | 25.81 | 38.15 | **1.08×** |

*Page-size caveat:* Under Linux virtualization on M4, Stage 2 loses 20–40% on string-heavy inputs
if its tape and string buffer are placed on mixed page sizes (one on 2 MiB transparent huge pages,
one on 4 KiB pages — reproduced with a plain two-stream C store loop in
[`scripts/pagesize_probe.sh`](scripts/pagesize_probe.sh)). Under default 4 KiB heap pages,
`exe/simdjson` is unaffected.

---

## How it works

The assembly and proofs are structured in five layers:

1. **Hand-tuned AArch64 assembly ([`asm/stage1.S`](asm/stage1.S), [`asm/stage2.S`](asm/stage2.S), [`asm/simdjson.S`](asm/simdjson.S)):**
   - **Stage 1 (`_simdjson_stage1_lut`, 1,230 instructions):** 64-byte/iter sticky 3-mode NEON
     indexer (Mode 0: ASCII + no backslashes, 2-mask fast path; Mode 2: UTF-8 + no backslashes
     using Keiser–Lemire SIMD UTF-8 validation; Mode 1: full 3-mask escape-chain path) using `TBL`,
     `PMULL` (`prefixXor`), `EOR3`, and a 4-block delayed ring buffer for flattening.
   - **Stage 2 (`_simdjson_stage2`, 2,540 instructions):** Threaded direct-dispatch parser with a
     NEON running-minimum control-character check for strings, container back-links stored directly
     in the tape (arbitrary nesting depth, 2,480-byte fixed stack), and a 3-tier exact
     decimal-to-double converter (Clinger → Eisel–Lemire → stack-allocated big-integer fallback).
   - **Driver (`_start`, ~130 instructions + 26-instruction `.Lexe_used` tail walk):** Zero-libc
     Linux binary using only `brk`, `read`, `write`, and `exit_group`, wrapped by
     [`scripts/mkelf.py`](scripts/mkelf.py) into a 2-segment static ELF (`r-x` at `0x400000`,
     `r--` at `0x404000` holding both lookup tables).
2. **ELF byte pinning & loading ([`SimdJson/Exe/FileContents.lean`](SimdJson/Exe/FileContents.lean), [`SimdJson/Exe/Load.lean`](SimdJson/Exe/Load.lean)):**
   `chunked_file_bytes%` pins `exe/simdjson` by SHA-256; kernel-checked `decide +kernel` proofs
   verify that the ELF bytes contain the exact 3,902 instruction words and both lookup tables;
   DeepMind's `ElfImage.parse` + loader theorems construct the initial separation-logic state.
3. **Stage 1 proof ([`SimdJson/Proofs/Stage1Correct.lean`](SimdJson/Proofs/Stage1Correct.lean)):**
   Proves the NEON/SWAR bit-twiddling (`PMULL` = prefix-XOR, Keiser–Lemire SIMD UTF-8 = RFC 3629
   DFA) and separation-logic loop invariants for all three modes + ring drain + tail copy.
4. **Stage 2 proof via erased abstract machine ([`SimdJson/Model/Stage2.lean`](SimdJson/Model/Stage2.lean), [`SimdJson/Proofs/Stage2Statement.lean`](SimdJson/Proofs/Stage2Statement.lean)):**
   Splits into two independent halves: (a) a pure proof that an abstract state machine produces a
   tape decoding to `(parseJson input).bind toDom`, and (b) a machine-code proof that every
   threaded assembly handler simulates one step of that machine safely (including sentinel/padding
   reads). The abstract machine disappears from the final theorem.
5. **Whole-binary composition & parser elimination ([`SimdJson/Exe/Assemble.lean`](SimdJson/Exe/Assemble.lean), [`SimdJson/Exe/Headline.lean`](SimdJson/Exe/Headline.lean)):**
   Lifts both kernel proofs into the ELF image, proves `ReadPhase → Stage1 → Stage2 → StringsEnd →
   WriteAll → exit_group`, and eliminates `parseJson` and `decimalToBinary64`'s algorithm via pure
   equivalence proofs against [`JsonGrammar`](SimdJson/Spec/Grammar.lean) and exact rational
   IEEE-754 rounding ([`Binary64.lean`](SimdJson/Spec/Binary64.lean)).

---

## Trust base, limits, and how this was built

**What you have to read to audit the claim:**
- [`SimdJson/Main.lean`](SimdJson/Main.lean) and [`SimdJson/Exe/Headline.lean`](SimdJson/Exe/Headline.lean) — the headline statements.
- [`SimdJson/Spec/Grammar.lean`](SimdJson/Spec/Grammar.lean) and `Json` / `JsonNumber` / `utf8Encode` in [`SimdJson/Spec/Json.lean`](SimdJson/Spec/Json.lean) — declarative RFC 8259 grammar and RFC 3629 UTF-8.
- [`SimdJson/Spec/Binary64.lean`](SimdJson/Spec/Binary64.lean) — exact rational IEEE-754 `roundTiesToEven` characterization.
- [`SimdJson/Format/Tape.lean`](SimdJson/Format/Tape.lean) (`toDom`, `decodeTape`) and [`SimdJson/Exe/Spec.lean`](SimdJson/Exe/Spec.lean) (`decodeOutput`, `memoryNeeded`).
- [`SimdJson/Exe/Statement.lean`](SimdJson/Exe/Statement.lean) (`elf`, `syscalls`) and [`third_party/arm64-semantics`](third_party/arm64-semantics) — byte-for-byte unmodified from `google-deepmind/code-verification` commit `b0f729a` (with non-library directories `Arm64/Testing/`, `CaseStudies/`, `VerifiedLibraries/`, `scripts/`, `tools/` omitted).

**What is trusted:**
- Lean 4's kernel, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and Lean's
  **compiled native** `bv_decide` LRAT checker (`Lean.ofReduceBool`-style compiler trust for the
  571 bitvector sub-lemmas; zero `bv_decide` axioms under the pure grammar, rounding, printer, and
  non-vacuity theorems).
- DeepMind's [`third_party/arm64-semantics`](third_party/arm64-semantics) AArch64/Linux model.

**Explicit limits and caveats:**
- **Input size & JSON dialect:** Inputs must be `< 2 GiB` (≥ 2 GiB exits `2`). Where RFC 8259
  leaves room, the spec matches default `simdjson::dom` (`5.3.0`): lone `\u` surrogates rejected,
  duplicate object keys preserved in order, no BOM, `-0` parsed as integer `0` (while `-0.0` is
  double `-0.0`), bare integers outside `[-2^63, 2^64)` rejected with exit `1` rather than coerced
  to `double`, and floats rounding to ∞ rejected with exit `1`.
- **Output specification:** The theorem guarantees `decodeOutput stdout = some value` (well-formed
  tape with valid pointers, counts, and NUL-terminated strings decoding to `value`), not byte-level
  uniqueness. Empirical tests (`scripts/exe_check.py`) also verified byte-identical output against
  `simdjson::dom` on 11,718 corpus inputs and 3,000 round-tripped documents.
- **Syscall & process model gaps vs. real Linux:**
  - In `arm64-semantics`, `read` and `write` deliver complete transfers (up to `MAX_RW_COUNT`)
    without short reads/writes or signals. In real Linux, the assembly loops properly on short
    reads/writes, **but** treats `-EINTR` (`-4`) as a fatal I/O error (exiting `3` rather than
    retrying).
  - `brk` models physical OOM synchronously (transitioning to `.OutOfMemory`) rather than Linux's
    lazy overcommit + `SIGKILL` on page fault, and `ElfImage.loadState` initializes `brk` at fixed
    `0x40e000` (non-randomized `brk`; the assembly itself queries `brk(0)` dynamically so it runs
    under ASLR in practice, though the proof does not quantify over randomized `brk` bases).
- **CPU extensions:** Stage 1 uses `PMULL` and `EOR3` (`FEAT_SHA3`, ARMv8.2+); `arm64-semantics`
  evaluates both unconditionally, so running the binary requires hardware supporting them (e.g.,
  Apple Silicon, Graviton3+).
- **Unverified code:** The C header (`include/verified_simdjson.h`) and benchmark harnesses
  (`bench/`) are not verified.

**Note on AI-assisted development:** The Lean proofs (~96k LOC) and much of the assembly
optimization were developed with AI coding agents (Claude). Nothing in the agent-authored proof
code is trusted: Lean's kernel checks every proof from scratch against the small specifications
listed above and DeepMind's unmodified machine model.

---

## Repository layout

| Path | Contents |
|---|---|
| [`SimdJson/Main.lean`](SimdJson/Main.lean) | Top-level theorems `simdjson_accepts_json`, `simdjson_rejects_invalid` + companions |
| [`SimdJson/Spec/`](SimdJson/Spec) | Declarative RFC 8259 grammar (`Grammar.lean`), reference parser (`Json.lean`), rational IEEE-754 spec (`Binary64.lean`), Stage 1 spec |
| [`SimdJson/Format/`](SimdJson/Format) | `simdjson::dom` tape format, `toDom`, `decodeTape`, `printJson`, Stage 2 table specs |
| [`SimdJson/Model/`](SimdJson/Model) | Erased abstract state machine for Stage 2 |
| [`SimdJson/Proofs/`](SimdJson/Proofs) | Stage 1, Stage 2, pipeline, RFC grammar equivalence, rounding, and print-parse proofs |
| [`SimdJson/Exe/`](SimdJson/Exe) | ELF byte pinning, loader, kernel lifting, `ReadPhase`, `ParsePhase`, `StringsEnd`, whole-binary assembly |
| [`asm/`](asm) | `stage1.S`, `stage2.S`, generated single-file `simdjson.S`, and `stage1_lut.c` |
| [`exe/simdjson`](exe/simdjson) | The verified 61 KiB static Linux AArch64 ELF binary |
| [`bench/`](bench), [`scripts/`](scripts) | Whole-process and in-process benchmarks (`bench/exe/Dockerfile`, `scripts/fetch_bench_deps.sh`), corpus/round-trip checkers, page-size probes, and Stage 2 speed lab |
| [`VERIFICATION_FINDINGS.md`](VERIFICATION_FINDINGS.md) | Real bugs discovered by verification and specification checks |
| [`third_party/arm64-semantics/`](third_party/arm64-semantics) | Unmodified Google DeepMind AArch64 ISA semantics and `ProofLib` (`b0f729a`, Apache 2.0) |

## License

Licensed under the [Apache License 2.0](LICENSE). See [`NOTICE`](NOTICE) for third-party
attribution of `third_party/arm64-semantics` (Copyright 2026 Google LLC, Apache 2.0).
