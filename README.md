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
- **Milestone 1:** Verified `simdjson` Stage 1 (64-byte NEON structural indexer + UTF-8 validation) benchmarked against upstream `simdjson` Stage 1 on Apple M4 Pro.
- **Milestone 2:** Verified Stage 2 RFC 8259 validator + structural tape (grammar, NEON string unescaping, exact number syntax + integer parsing).
