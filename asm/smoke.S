// Iconic simdjson Stage 1 primitive: 64-bit prefix-XOR via ARM64 PMULL.
// Computes: out[i] = XOR_{j=0..i} mask[j]  (converts quote bitmask -> in-string bitmask)
//
// C signature (AAPCS64 / Darwin ARM64):
//   uint64_t simdjson_prefix_xor(uint64_t quote_mask);
//
// Preserves x18 (macOS platform register) and all callee-saved registers.
    .text
    .p2align 2
    .globl _simdjson_prefix_xor
_simdjson_prefix_xor:
    fmov    d0, x0
    movi    d1, #0xffffffffffffffff
    pmull   v0.1q, v0.1d, v1.1d
    fmov    x0, d0
    ret
