# verified-simdjson

Formally verified, hand-tuned AArch64 `simdjson`-style JSON scanner/parser for Apple Silicon,
proved directly over assembled Mach-O machine code using DeepMind's [`arm64-semantics`](third_party/arm64-semantics) in Lean 4.

## Pipeline

1. **Write AArch64 assembly** in `asm/*.S` (targeting Apple Silicon NEON / `PMULL` / `TBL` / `EOR3`, preserving `x18`).
2. **Assemble & benchmark natively on macOS** with `clang -arch arm64 -mcpu=native` (`make smoke`).
3. **Extract exact `.text` machine code** from the Mach-O `.o` (verifying 0 relocations) into `SimdJson/Generated/*.lean` (`make extract`).
4. **Prove correctness in Lean 4** against `Arm64.Trusted.ISA` (`make lean`).

## Roadmap

- **Milestone 0 (done):** Native Mach-O `.text` extraction + verified `PMULL` 64-bit `prefixXor` smoke test.
- **Milestone 1 (done):** Verified Stage 1, `asm/stage1.S` (`simdjson_stage1_lut`): 64-byte NEON structural indexer (structural characters, opening and closing quotes, scalar starts), RFC 3629 UTF-8 validation, per-block backslash bitmap. The theorem is `SimdJson.Stage1.stage1_correct` in `SimdJson/Proofs/Stage1Correct.lean`; `lake build` checks it from source.
- **Milestone 2 (in progress):** Verified Stage 2, `asm/stage2.S` (`simdjson_stage2`): RFC 8259 grammar, string unescaping, integer and floating-point number parsing, `simdjson::dom`-compatible tape. The reference spec is `SimdJson.Spec.parseJson` (`SimdJson/Spec/Json.lean`); the machine code is extracted (`SimdJson/Generated/Stage2Code.lean`) but not yet proved.
- **Milestone 3:** One end-to-end theorem for the two stages together.

`asm/stage1.S` and `asm/stage2.S` are the only kernel sources. The speed lab (`scripts/s2lab.sh`, `scripts/exp2/ab.sh`, `bench/exp2/`) links generated copies of them under their historical names (`s1x`, `k3`).
