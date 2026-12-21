# verified-simdjson

A hand-tuned AArch64 `simdjson`-style JSON parser, proved end-to-end from raw ELF bytes
([`exe/simdjson`](exe/simdjson), 61 KiB static Linux binary, zero libc) in Lean 4 against Google
DeepMind's unmodified [`arm64-semantics`](third_party/arm64-semantics)
(`google-deepmind/code-verification` commit `b0f729a`).

## Main theorems

[`SimdJson/Main.lean`](SimdJson/Main.lean) proves total correctness directly over the
SHA-256-pinned bytes of [`exe/simdjson`](exe/simdjson):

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

For any byte sequence `< 2 GiB` and any valid Linux startup with `25 * len + 2 MiB` memory,
`ExeRunsTo` guarantees termination with no crash, signal, or `stderr`: valid RFC 8259 JSON whose
numbers `simdjson::dom` can represent exits `0` with a well-formed tape decoding to `value`;
everything else exits `1` with empty `stdout`. Zero `sorry`, custom axioms, or `native_decide`
(Lean's 3 standard axioms + 571 `bv_decide` LRAT axioms; zero `bv_decide` on the grammar, rounding,
and non-vacuity proofs).

Companion theorems in [`SimdJson/Main.lean`](SimdJson/Main.lean) and
[`SimdJson/Exe/Theorems.lean`](SimdJson/Exe/Theorems.lean):

| Theorem | What it proves |
|---|---|
| `simdjson_refuses_long_text` | Inputs `≥ 2 GiB` exit `2` with empty `stdout` (given 2 GiB + 1 MiB memory). |
| `simdjson_round_trip` | Printing any well-formed `DomValue` (`printJson`) and running `exe/simdjson` decodes back to that exact value. |
| `Exe.exe_parses_json_or_stops` | With no memory assumption, the binary either answers correctly or stops for OOM (only when `< memoryNeeded n`). Never returns a wrong answer. |
| `Exe.exe_correct_standard` | Same under `arm64-semantics`'s full modeled Linux syscall table (binary uses only `read`, `write`, `brk`, `exit_group`). |
| `Exe.valid_start_exists` | Non-vacuity: for every `stdin`, a valid `ProcessInputs` with `memoryNeeded` bytes exists. |
| `Exe.grammar_iff`, `grammar_unique` | The internal reference parser `parseJson` matches `JsonGrammar` exactly, with a unique value per text. |
| `Format.decimal_rounding`, `nearest_unique` | `decimalToBinary64` is the unique exact rational IEEE-754 `roundTiesToEven` function (`none` iff it rounds to ∞). |

---

## Verification highlights

- **Erased abstract machine ([`SimdJson/Model/Stage2.lean`](SimdJson/Model/Stage2.lean)):** Splits
  2,540 instructions of indirect-branched threaded assembly into a pure proof over a 7-state
  abstract machine and per-handler machine-code simulation proofs (including fast-path padding
  peeks). The abstract machine vanishes from the final theorem.
- **Verified 3-tier float conversion ([`SimdJson/Spec/Binary64.lean`](SimdJson/Spec/Binary64.lean),
  [`SimdJson/Proofs/Stage2FloatCorrect.lean`](SimdJson/Proofs/Stage2FloatCorrect.lean)):**
  Clinger → Eisel–Lemire (`umulh` + 651-entry 128-bit `powerOfFive128` table) → stack big-int
  fallback proved down to ARM64 instructions against an exact rational `roundTiesToEven` spec.
- **Compositional ELF lifting & chunked pinning ([`SimdJson/Exe/Kernels.lean`](SimdJson/Exe/Kernels.lean),
  [`SimdJson/Exe/FileBytes.lean`](SimdJson/Exe/FileBytes.lean),
  [`SimdJson/Exe/FileContents.lean`](SimdJson/Exe/FileContents.lean)):** Standalone kernel proofs
  lift directly into the static ELF once checked `svc`-free; 4 KiB chunked list literals + 2 KiB
  `decide +kernel` slices verify all 61 KiB of ELF bytes without blowing Lean's kernel stack.
- **~500-line declarative TCB:** Proving `parseJson ↔ JsonGrammar` (direct RFC 8259 inductive
  rules) and rational rounding uniqueness erases every reference algorithm from the headline
  statements.
- **Bugs fuzzing missed ([`VERIFICATION_FINDINGS.md`](VERIFICATION_FINDINGS.md)):** An OOB
  read/write on truncated input with adversarial padding (`S2-2`, fixed with 0 added loop
  instructions), a 2 GiB signed `sxtw` overflow in Stage 1 (`S1-1`), and a 19-digit exponent
  table-offset bug (`S2-1`).

---

## Speed (Apple M4)

Measured on **a single Apple M4** across 12 standard `simdjson` files (65 KB–67 MB) against
**`simdjson 5.3.0`** (`b26f71a`), **`yyjson 0.13.0`** (`be9bd74`), and **`sonic-cpp`**
(`3ecbef2`):

- **In-process (native macOS, proved kernels):** **5.02 GB/s** geomean (**1.60×** `simdjson::dom`
  on identical flat-tape output; **1.53×** vs. best of all three; Stage 1 alone hits **13.0 GB/s**).
- **Whole-process ([`exe/simdjson`](exe/simdjson), Linux AArch64 VM on M4):** **1.12×–1.72×**
  faster than `simdjson::dom` writing byte-identical tape to `/dev/shm` (**1.12×–1.25×** on
  65–67 MB files where process startup is negligible).

**What buys the speed** ([`asm/stage1.S`](asm/stage1.S), [`asm/stage2.S`](asm/stage2.S)):
sticky 3-mode Stage 1 (ASCII fast path skips UTF-8 and escape chains; `PMULL`/`EOR3` + 4-block
ring buffer + bidirectional CTZ flattening), a cross-stage backslash bitmap for zero-scan short
strings, a deferred NEON `umin` control-character check evaluated once at EOF, threaded
direct-dispatch Stage 2 handlers with zero-join tails, and **arbitrary nesting depth in 2,480 B of
stack** by storing parent back-links inside open tape slots.

**Caveats:**
- **M4 only:** Tuned and measured on one Apple M4; not benchmarked on bare-metal Linux or
  Graviton/Neoverse.
- **Representation:** `verified-simdjson` and `simdjson::dom` emit the same flat tape
  (`uint64_t[]` + string buffer). `yyjson` and `sonic-cpp` build pointer/tree DOMs (reference
  baselines); `simdjson::ondemand` is not benchmarked.
- **Memory budget:** Reserves **`25 × len + 2 MiB`** virtual space (16× tape, 4× indices, 3×
  strings, 1× input, ~1/8× bitmap) vs. ~2–4× for `simdjson::dom` and ~1–2× for `yyjson` in-situ.
  Linux demand-pages `brk` lazily (~11.8k minor faults on 65 MB), though strict overcommit limits
  hit `brk` earlier.
- **Harness:** In-process runs call the proved kernels from an unverified C++ harness
  ([`bench/exe/inproc_bench.cpp`](bench/exe/inproc_bench.cpp)) with warm buffers and preconditions
  assumed outside the timer; whole-process runs time the proved static ELF end-to-end inside an
  OrbStack Linux VM (`-mcpu=apple-m4 -O3 -static` for competitors).

Reproduce on a fresh clone (Docker required for Linux runs):
```sh
make bench-deps bench-image
make inproc-bench   # or: make exe-bench
```

### In-process kernel throughput (Apple M4, native macOS, median GB/s — higher is better)

Apple clang 17.0.0 (`-arch arm64 -mcpu=native -O3 -DNDEBUG`, [`scripts/inproc_bench.py`](scripts/inproc_bench.py)):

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

Same harness inside the Linux AArch64 VM (`Debian clang 19.1.7 -mcpu=apple-m4 -O3 -DNDEBUG`):
**4.74 GB/s** geomean (**1.55×** `simdjson::dom`, **1.48×** vs. best other, 1.27×–1.92× across all
12 files).

### Whole-process Linux binary (`exe/simdjson`, Linux VM on M4, median ms — lower is better)

`aarch64 7.2.12-orbstack`, 4 KiB pages, `Debian clang 19.1.7 -mcpu=apple-m4 -O3 -static`
([`scripts/exe_bench.py`](scripts/exe_bench.py)). On 65–150 KB files, `exe/simdjson` also avoids
~0.1 ms of static glibc startup/teardown; on 65–67 MB files startup is negligible.

#### 1. Writing byte-identical tape to `/dev/shm`

Both programs read `stdin`, parse, walk the tape to compute `nstr`, and write
`[nwords][nstr][tape][strbuf]` to `/dev/shm`. [`cli_simdjson_write.cpp`](bench/exe/cli_simdjson_write.cpp)
reads `simdjson::dom`'s internal tape/strbuf with a branched walk matching `.Lexe_used` (~3.1 ms
user time on `zz_big_canada64M.json` vs. ~4.2 ms for `.Lexe_used`):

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

#### 2. Parse and exit (`/dev/null` for `exe/simdjson`; competitors write nothing)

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

*Page-size note:* Under Linux virtualization on M4, mixing 2 MiB THP and 4 KiB pages across the
tape and string buffers costs 20–40% on string-heavy inputs (reproduced in a plain two-stream C
store loop in [`scripts/pagesize_probe.sh`](scripts/pagesize_probe.sh)). Default 4 KiB heap pages
are unaffected.

---

## Verify it yourself

Requires Lean `v4.34.0` (fetched automatically via [`lean-toolchain`](lean-toolchain) with `elan`)
and `sha256sum`. All Lean dependencies are vendored (`third_party/arm64-semantics`):

```sh
# 1. Confirm exe/simdjson matches the SHA-256 pinned in SimdJson/Exe/Statement.lean
sha256sum exe/simdjson
# 61bb28e4a40bd778bca34697cb0447c943c41dc66c424f4f2133bb64d86b8caf  exe/simdjson

# 2. Check all proofs (~4.5 min from scratch on a 12-core machine)
lake build

# 3. Audit axioms
lake env lean --stdin << 'EOF'
import SimdJson.Main
#print axioms SimdJson.simdjson_accepts_json
#print axioms SimdJson.simdjson_rejects_invalid
#print axioms SimdJson.Exe.valid_start_exists
#print axioms SimdJson.Exe.grammar_iff
#print axioms SimdJson.Format.decimal_rounding
EOF
```

Expected output: `[propext, Classical.choice, Quot.sound]` only on the pure spec theorems, and the
same 3 axioms + 571 `._native.bv_decide.ax_*` LRAT axioms on the binary theorems.

---

## Trust base & limits

**Spec files to audit (~500 lines):**
- [`SimdJson/Main.lean`](SimdJson/Main.lean) — headline theorems and `ExeRunsTo`.
- [`SimdJson/Spec/Grammar.lean`](SimdJson/Spec/Grammar.lean) + `Json` / `JsonNumber` / `utf8Encode` in [`SimdJson/Spec/Json.lean`](SimdJson/Spec/Json.lean) — RFC 8259 & RFC 3629 UTF-8.
- `toDom` / `decodeTape` in [`SimdJson/Format/Tape.lean`](SimdJson/Format/Tape.lean), [`SimdJson/Spec/Binary64.lean`](SimdJson/Spec/Binary64.lean), and `decodeOutput` / `memoryNeeded` in [`SimdJson/Exe/Spec.lean`](SimdJson/Exe/Spec.lean).
- [`SimdJson/Exe/Statement.lean`](SimdJson/Exe/Statement.lean) (`elf`, `syscalls`) and unmodified [`third_party/arm64-semantics`](third_party/arm64-semantics) (`b0f729a`, non-library dirs omitted).

**Trusted external components:** Lean 4's kernel, Lean's native compiled `bv_decide` LRAT checker
(for the 571 bitvector sub-lemmas), and DeepMind's `arm64-semantics` AArch64/Linux model.

**Explicit limits:**
- **Dialect & size:** Inputs `< 2 GiB` (`≥ 2 GiB` exits `2`). Matches `simdjson::dom` (`5.3.0`):
  lone `\u` surrogates rejected, duplicate keys preserved in order, no BOM, `-0` → int `0` (while
  `-0.0` → double `-0.0`), bare integers outside `[-2^63, 2^64)` and floats rounding to ∞ rejected
  with exit `1`.
- **Output uniqueness:** Guarantees `Exe.decodeOutput stdout = some value` (well-formed tape
  decoding to `value`), not byte-level uniqueness of unreferenced string-buffer bytes;
  [`scripts/exe_check.py`](scripts/exe_check.py) empirically verified byte-identical output against
  `simdjson::dom` across 11,718 corpus + 3,000 round-trip inputs.
- **Linux model gaps:** `arm64-semantics` models complete `read`/`write` transfers (the binary
  loops on short transfers in real Linux, but exits `3` on `-EINTR` instead of retrying), models
  `brk` OOM synchronously rather than lazy overcommit + `SIGKILL`, fixes `brkStart = 0x40e000` (the
  binary queries `brk(0)` dynamically for ASLR), and evaluates `PMULL`/`EOR3` (`FEAT_SHA3`,
  ARMv8.2+) unconditionally.
- **Unverified files:** [`include/verified_simdjson.h`](include/verified_simdjson.h) and `bench/`.

**AI-assisted development:** The Lean proofs (~96k LOC) and much of the assembly tuning were
developed with Claude. None of the agent-written proof code is trusted: Lean's kernel checks every
proof from scratch against the ~500-line spec above and DeepMind's unmodified machine model.

---

## Repository layout

| Path | Contents |
|---|---|
| [`SimdJson/Main.lean`](SimdJson/Main.lean) | Top-level theorems (`simdjson_accepts_json`, `simdjson_rejects_invalid`, companions) |
| [`SimdJson/Spec/`](SimdJson/Spec) | RFC 8259 grammar (`Grammar.lean`), reference parser (`Json.lean`), rational IEEE-754 spec (`Binary64.lean`), Stage 1 spec |
| [`SimdJson/Format/`](SimdJson/Format) | `simdjson::dom` tape format, `toDom`, `decodeTape`, `printJson`, Stage 2 table specs |
| [`SimdJson/Model/`](SimdJson/Model) | Erased abstract state machine for Stage 2 |
| [`SimdJson/Proofs/`](SimdJson/Proofs) | Stage 1, Stage 2, pipeline, RFC grammar equivalence, rounding, and print-parse proofs |
| [`SimdJson/Exe/`](SimdJson/Exe) | ELF byte pinning, loader, kernel lifting, `ReadPhase`, `ParsePhase`, `StringsEnd`, whole-binary assembly |
| [`asm/`](asm) | `stage1.S`, `stage2.S`, generated single-file `simdjson.S`, and `stage1_lut.c` |
| [`exe/simdjson`](exe/simdjson) | Verified 61 KiB static Linux AArch64 ELF binary |
| [`bench/`](bench), [`scripts/`](scripts) | Benchmarks (`bench/exe/Dockerfile`, `scripts/fetch_bench_deps.sh`), corpus/round-trip checkers, page-size probes |
| [`VERIFICATION_FINDINGS.md`](VERIFICATION_FINDINGS.md) | Real bugs discovered by verification and spec checks |
| [`third_party/arm64-semantics/`](third_party/arm64-semantics) | Unmodified Google DeepMind AArch64 ISA semantics & `ProofLib` (`b0f729a`, Apache 2.0) |

## License

[Apache License 2.0](LICENSE). See [`NOTICE`](NOTICE) for third-party attribution of
`third_party/arm64-semantics` (Copyright 2026 Google LLC, Apache 2.0).
