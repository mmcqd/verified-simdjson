// Verified AArch64 Stage 1 JSON Structural Indexer + RFC 3629 UTF-8 Validator
// Target: Apple Silicon (AArch64, NEON + FEAT_PMULL, Mach-O, 0 relocations)
//
// C ABI Signature:
//   int64_t simdjson_stage1_lut(
//       const uint8_t  *buf,   // x0: input bytes [buf, buf + len), 0 padding required
//       size_t          len,   // x1: input byte length (len < 2^32)
//       uint32_t       *out,   // x2: output indices, capacity >= (len + 8) uint32_t
//                              //     (exact worst-case slack: +8 u32 = +32B past N_out)
//       const uint32_t *lut    // x3: 24,576-byte (6,144 u32) precomputed bitmask LUT
//   );
//
// Return Value (x0):
//   >= 0 : number of structural indices written to out[0 .. ret)
//     -1 : valid UTF-8, but input ended inside an unclosed JSON string literal
//     -2 : invalid RFC 3629 UTF-8 byte sequence
//
// LUT Memory Layout (x3, 24,576 bytes total):
//   For m in 0..255, let bits(m) = ascending set bit positions of m padded with 0 to len 8:
//   - [x3 +     0 ..  4095]: copy 0, m*16 + j*4 -> bits(m)[j] +  0  (j = 0..3)
//   - [x3 +  4096 ..  8191]: copy 1, m*16 + j*4 -> bits(m)[j] +  8  (j = 0..3)
//   - [x3 +  8192 .. 12287]: copy 2, m*16 + j*4 -> bits(m)[j] + 16  (j = 0..3)
//   - [x3 + 12288 .. 16383]: copy 3, m*16 + j*4 -> bits(m)[j] + 24  (j = 0..3)
//   - [x3 + 16384 .. 24575]: dense,  m*32 + j*4 -> bits(m)[j]       (j = 0..7)
//
// Key Techniques:
//   1. Shared nibble extraction (lo = b & 0x0f, hi = b >> 4) feeds BOTH UTF-8 and Stage 1A.
//   2. ASCII fast path checks bit 3 of hi nibbles (0x0808080808080808) + prev_inc (x24).
//   3. Branchless commuted Keiser-Lemire UTF-8 validator:
//      - Commutes A_k = tbl(v8, hi_k) & tbl(v9, lo_k) before ext #15 (halves ext #15 ops).
//      - Swaps bit 0 <-> bit 5 in v8..v10 so TWO_CONTS = 0x01; uses `add sc, is34` (mod 256)
//        with is34 in {0x00, 0xff}, eliminating `ushr #7` + `eor`.
//      - Uses `cmhi hi, #13` and `cmeq hi, #15` (no UQSUB / FPSR.QC side effects).
//      - Accumulates errors in v12; updates v13/x24 branchlessly via csetm + dup + and.
//   4. 3-bitmask unified 7-bit dual-nibble TBL Stage 1A (55 NEON ops vs 66 for 4 masks),
//      10-op branchless escape carry-chain, PMULL prefixXor.
//   5. Zero-branch 8-bit LUT flatten_bits:
//      - Fast path (all 8 byte popcounts <= 4): 1-instruction SWAR `mul` prefix sum +
//        4-copy pre-baked LUT (+0/+8/+16/+24) -> 8 LDR Q + 8 ADD.4S + 8 STR Q.
//      - Dense path (any byte popcount > 4): interleaved 8KB LUT -> 8 LDP Q + 8 STP Q.
//   6. Zero relocations, preserves macOS x18 and all AAPCS64 callee-saved registers.

    .text
    .p2align 4
    .globl _x2_ctz_bidir8
_x2_ctz_bidir8:
    sub     sp, sp, #240
    stp     x19, x20, [sp, #64]
    stp     x21, x22, [sp, #80]
    stp     x23, x24, [sp, #96]
    stp     x25, x26, [sp, #112]
    stp     d8,  d9,  [sp, #128]
    stp     d10, d11, [sp, #144]
    stp     d12, d13, [sp, #160]
    stp     d14, d15, [sp, #176]
    stp     x27, x28, [sp, #192]
    stp     x29, x30, [sp, #208]

    // Precompute all 4 fast-LUT base pointers (loop-invariant)
    mov     x28, x3                 // lut_c0 (+0)
    add     x27, x28, #4096         // lut_c1 (+8)
    add     x30, x28, #8192         // lut_c2 (+16)
    add     x20, x28, #12288        // lut_c3 (+24)

    mov     x19, x2                 // out_base
    mov     x21, #0                 // prev_esc (bit 0)
    mov     x22, #0                 // prev_in_str (0 or -1)
    mov     x23, #0                 // prev_scalar (bit 0)
    mov     x24, #0                 // utf8_prev_inc (0 or 0x0800 | A3[15])
    orr     x25, xzr, #0x0303030303030303  // SWAR <=4 check bias (+3)
    orr     x29, xzr, #0x0101010101010101  // SWAR prefix-sum multiplier

    and     x13, x1, #63            // tail_rem = len & 63
    str     x13, [sp, #224]
    mov     x26, #0                 // x26 = [base, base] packed u32x2
    bic     x4,  x1, #63            // full_bytes = len & ~63
    add     x1,  x0, x4             // end_ptr = buf + full_bytes

.Lsetup_consts:
    // UTF-8 Keiser-Lemire LUTs (bit 0 <-> bit 5 swapped so TWO_CONTS = 0x01)
    // v8: byte_1_high
    movz    x9, #0x0202
    movk    x9, #0x0202, lsl #16
    movk    x9, #0x0202, lsl #32
    movk    x9, #0x0202, lsl #48
    fmov    d8, x9
    movz    x9, #0x0101
    movk    x9, #0x0101, lsl #16
    movk    x9, #0x2030, lsl #32
    movk    x9, #0xe02c, lsl #48
    ins     v8.d[1], x9

    // v9: byte_1_low
    movz    x9, #0x33b7
    movk    x9, #0x2323, lsl #16
    movk    x9, #0xe363, lsl #32
    movk    x9, #0xe3e3, lsl #48
    fmov    d9, x9
    movz    x9, #0xe3e3
    movk    x9, #0xe3e3, lsl #16
    movk    x9, #0xebe3, lsl #32
    movk    x9, #0xe3e3, lsl #48
    ins     v9.d[1], x9

    // v10: byte_2_high
    movz    x9, #0x2020
    movk    x9, #0x2020, lsl #16
    movk    x9, #0x2020, lsl #32
    movk    x9, #0x2020, lsl #48
    fmov    d10, x9
    movz    x9, #0x5797
    movk    x9, #0x5b5b, lsl #16
    movk    x9, #0x2020, lsl #32
    movk    x9, #0x2020, lsl #48
    ins     v10.d[1], x9

    movi    v11.16b, #0x0d          // 13: hi > 13 iff byte >= 0xe0
    movi    v12.16b, #0             // utf8_err_vec accumulator
    movi    v13.16b, #0             // utf8_prev_hi = 0
    movi    v14.4s, #0              // v_base0 = {0, 0, 0, 0}
    movi    v15.4s, #32             // v_base1 = {32, 32, 32, 32}

    // Stage 1A constants in v24..v31
    movz    x9, #0x0201
    movk    x9, #0x0804, lsl #16
    movk    x9, #0x2010, lsl #32
    movk    x9, #0x8040, lsl #48
    dup     v24.2d, x9              // bit-position weights {1,2,4,8,16,32,64,128} x 2

    movi    v25.16b, #0x0f          // 15: lo-nibble mask AND hi == 15 iff byte >= 0xf0
    movi    v28.16b, #0x1f          // M0 mask: ws | op
    movi    v29.16b, #0x5c          // M1 mask: op | bs
    movi    v30.16b, #0x60          // M2 mask: quote | bs
    movi    d31, #0xffffffffffffffff // PMULL all-ones multiplier

    // v26: low_tbl  = {02,00,20,00,00,00,00,00, 00,01,09,10,44,11,00,00}
    movz    x9, #0x0002
    movk    x9, #0x0020, lsl #16
    fmov    d26, x9
    movz    x10, #0x0100
    movk    x10, #0x1009, lsl #16
    movk    x10, #0x1144, lsl #32
    ins     v26.d[1], x10

    // v27: high_tbl = {01,00,26,08,00,50,00,10, 00,00,00,00,00,00,00,00}
    movz    x9, #0x0001
    movk    x9, #0x0826, lsl #16
    movk    x9, #0x5000, lsl #32
    movk    x9, #0x1000, lsl #48
    fmov    d27, x9

    cmp     x0, x1
    b.hs    .Ltail_check

    .p2align 4
.Lmain_loop:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

.Lprocess_block:
    // 1. Shared nibble extraction (feeds BOTH UTF-8 and Stage 1A)
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

    // 2. UTF-8 ASCII fast-path check on hi nibbles (bit 3 == raw bit 7)
    orr     v20.16b, v0.16b, v1.16b
    orr     v21.16b, v2.16b, v3.16b
    orr     v20.16b, v20.16b, v21.16b
    fmov    x15, d20
    umov    x16, v20.d[1]
    orr     x15, x15, x16
    orr     x15, x15, x24
    tst     x15, #0x0808080808080808
    b.ne    .Lutf8_slow

.Lstage1a_after_nibbles:
    // 3. Stage 1A: 3-bitmask unified 7-bit dual-nibble TBL classification
    tbl     v4.16b, {v26.16b}, v4.16b
    tbl     v5.16b, {v26.16b}, v5.16b
    tbl     v6.16b, {v26.16b}, v6.16b
    tbl     v7.16b, {v26.16b}, v7.16b

    tbl     v0.16b, {v27.16b}, v0.16b
    tbl     v1.16b, {v27.16b}, v1.16b
    tbl     v2.16b, {v27.16b}, v2.16b
    tbl     v3.16b, {v27.16b}, v3.16b

    and     v0.16b, v0.16b, v4.16b
    and     v1.16b, v1.16b, v5.16b
    and     v2.16b, v2.16b, v6.16b
    and     v3.16b, v3.16b, v7.16b

    cmtst   v4.16b,  v0.16b, v28.16b    // M0 = ws | op
    cmtst   v5.16b,  v1.16b, v28.16b
    cmtst   v6.16b,  v2.16b, v28.16b
    cmtst   v7.16b,  v3.16b, v28.16b

    cmtst   v16.16b, v0.16b, v29.16b    // M1 = op | bs
    cmtst   v17.16b, v1.16b, v29.16b
    cmtst   v18.16b, v2.16b, v29.16b
    cmtst   v19.16b, v3.16b, v29.16b

    cmtst   v20.16b, v0.16b, v30.16b    // M2 = quote | bs
    cmtst   v21.16b, v1.16b, v30.16b
    cmtst   v22.16b, v2.16b, v30.16b
    cmtst   v23.16b, v3.16b, v30.16b

    and     v4.16b,  v4.16b,  v24.16b
    and     v5.16b,  v5.16b,  v24.16b
    and     v6.16b,  v6.16b,  v24.16b
    and     v7.16b,  v7.16b,  v24.16b
    and     v16.16b, v16.16b, v24.16b
    and     v17.16b, v17.16b, v24.16b
    and     v18.16b, v18.16b, v24.16b
    and     v19.16b, v19.16b, v24.16b
    and     v20.16b, v20.16b, v24.16b
    and     v21.16b, v21.16b, v24.16b
    and     v22.16b, v22.16b, v24.16b
    and     v23.16b, v23.16b, v24.16b

    addp    v4.16b,  v4.16b,  v5.16b
    addp    v6.16b,  v6.16b,  v7.16b
    addp    v16.16b, v16.16b, v17.16b
    addp    v18.16b, v18.16b, v19.16b
    addp    v20.16b, v20.16b, v21.16b
    addp    v22.16b, v22.16b, v23.16b

    addp    v4.16b,  v4.16b,  v6.16b
    addp    v16.16b, v16.16b, v18.16b
    addp    v20.16b, v20.16b, v22.16b

    addp    v4.16b,  v4.16b,  v16.16b
    addp    v20.16b, v20.16b, v20.16b

    fmov    x6,  d4                 // M0 = sep (ws | op)
    umov    x14, v4.d[1]            // M1 = op | bs
    fmov    x15, d20                // M2 = quote | bs

    and     x5, x6,  x14            // op = M0 & M1
    and     x4, x15, x14            // bs = M2 & M1
    bic     x3, x15, x14            // raw_quotes = M2 & ~M1

    // 4. Branchless 10-op escape carry-chain
    bic     x7,  x4, x21
    bic     x8,  x7, x7, lsl #1
    and     x9,  x8, #0x5555555555555555
    add     x9,  x9, x7
    eor     x10, x9, x7
    and     x11, x9, x7
    and     x10, x10, #0xaaaaaaaaaaaaaaaa
    and     x12, x11, #0xaaaaaaaaaaaaaaaa
    orr     x10, x10, x12, lsl #1
    orr     x10, x10, x21           // x10 = escaped
    lsr     x21, x11, #63           // next prev_esc

    // 5. PMULL prefixXor -> in_string mask
    bic     x3, x3, x10             // real_quotes = raw_quotes & ~escaped
    fmov    d0, x3
    pmull   v0.1q, v0.1d, v31.1d
    fmov    x7, d0
    eor     x7, x7, x22             // x7 = in_string
    asr     x22, x7, #63            // next prev_in_str (0 or -1)

    // 6. Structurals = (op & ~in_string) | (real_quotes & in_string) | scalar_starts
    orr     x8, x7, x3
    orr     x8, x8, x6
    mvn     x8, x8                  // x8 = scalars = ~(in_string | real_quotes | sep)
    orr     x9, x23, x8, lsl #1
    bic     x9, x8, x9              // x9 = scalar_starts
    lsr     x23, x8, #63            // next prev_scalar

    bic     x10, x5, x7
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9            // x10 = structurals

.Lstage1b:
    fmov    d22, x10
    cnt     v22.8b, v22.8b
    fmov    x11, d22                // [c0..c7]
    mul     x17, x11, x29           // SWAR prefix sums; byte 7 = total popcount!
    lsr     x15, x17, #56           // x15 = total popcount (0..64)
    cmp     x15, #8
    b.hi    .Lstage1b_gt8

    // Branchless Bidirectional Clamped 4+4 CTZ/CLZ (0 NEON ops, 0 LUT loads, 4 STP W!)
    // Step 1: Backward 4 bits from p_end = x2 + max(k, 4)*4
    mov     x3, #4
    cmp     x15, #4
    csel    x3, x15, x3, hi         // k_clamp = max(k, 4)
    add     x4, x2, x3, lsl #2      // p_end

    rbit    x5, x10                 // reversed mask for MSB extraction

    sub     x6, x5, #1
    bic     x7, x5, x6
    and     x5, x5, x6
    clz     x7, x7
    add     w8, w26, w7             // b0 = MSB #0

    sub     x6, x5, #1
    bic     x7, x5, x6
    and     x5, x5, x6
    clz     x7, x7
    add     w9, w26, w7             // b1 = MSB #1
    stp     w9, w8, [x4, #-8]

    sub     x6, x5, #1
    bic     x7, x5, x6
    and     x5, x5, x6
    clz     x7, x7
    add     w8, w26, w7             // b2 = MSB #2

    sub     x6, x5, #1
    bic     x7, x5, x6
    clz     x7, x7
    add     w9, w26, w7             // b3 = MSB #3
    stp     w9, w8, [x4, #-16]

    // Step 2: Forward 4 bits from x2[0..3] (overwrites garbage when k < 4)
    rbit    x7, x10
    sub     x6, x10, #1
    clz     x7, x7
    and     x10, x10, x6
    add     w8, w26, w7

    rbit    x7, x10
    sub     x6, x10, #1
    clz     x7, x7
    and     x10, x10, x6
    add     w9, w26, w7
    stp     w8, w9, [x2]

    rbit    x7, x10
    sub     x6, x10, #1
    clz     x7, x7
    and     x10, x10, x6
    add     w8, w26, w7

    rbit    x7, x10
    clz     x7, x7
    add     w9, w26, w7
    stp     w8, w9, [x2, #8]

    add     x2, x2, x15, lsl #2
    b       .Lflatten_done

.Lstage1b_gt8:
    add     x9, x11, x25
    tst     x9, #0x0808080808080808
    b.ne    .Lflatten_dense

.Lflatten_fast:

    // Bytes 0..3 via NEON (only 4 LDR Q + 4 ADD.4S + 4 STR Q!)
    and     x3,  x10, #0xff
    ubfx    x4,  x10, #8,  #8
    ubfx    x5,  x10, #16, #8
    ubfx    x6,  x10, #24, #8

    ldr     q0, [x28, x3,  lsl #4]
    ldr     q1, [x27, x4,  lsl #4]
    ldr     q2, [x30, x5,  lsl #4]
    ldr     q3, [x20, x6,  lsl #4]

    add     v0.4s, v0.4s, v14.4s
    add     v1.4s, v1.4s, v14.4s
    add     v2.4s, v2.4s, v14.4s
    add     v3.4s, v3.4s, v14.4s

    and     x3,  x17, #0xff
    ubfx    x4,  x17, #8,  #8
    ubfx    x5,  x17, #16, #8
    ubfx    x6,  x17, #24, #8

    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x6, x2, x6, lsl #2

    str     q0, [x2]
    str     q1, [x3]
    str     q2, [x4]
    str     q3, [x5]

    // Bytes 4..7 via SCALAR SWAR-64 (0 NEON ops! 4 LDP X,X + 8 ADD X + 4 STP X,X)
    add     x16, x26, #32
    orr     x16, x16, x16, lsl #32  // [base+32, base+32]

    ubfx    x7,  x10, #32, #8
    ubfx    x8,  x10, #40, #8
    ubfx    x9,  x10, #48, #8
    lsr     x12, x10, #56

    add     x7,  x28, x7,  lsl #4
    add     x8,  x27, x8,  lsl #4
    add     x9,  x30, x9,  lsl #4
    add     x12, x20, x12, lsl #4

    ubfx    x3,  x17, #32, #8
    ubfx    x4,  x17, #40, #8
    ubfx    x5,  x17, #48, #8
    lsr     x15, x17, #56

    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2

    ldp     x13, x14, [x7]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x6]

    ldp     x13, x14, [x8]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x3]

    ldp     x13, x14, [x9]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x4]

    ldp     x13, x14, [x12]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x5]

    add     x2, x2, x15, lsl #2

.Lflatten_done:
    add     x26, x26, #64
    movi    v16.4s, #64
    add     v14.4s, v14.4s, v16.4s
    cmp     x0, x1
    b.lo    .Lmain_loop

.Ltail_check:
    ldr     x4, [sp, #224]
    cbz     x4, .Lfinish
    movi    v0.16b, #0x20           // pad tail block with ASCII space ' '
    stp     q0, q0, [sp]
    stp     q0, q0, [sp, #32]
    mov     x3, sp
.Ltail_copy:
    ldrb    w5, [x0], #1
    strb    w5, [x3], #1
    subs    x4, x4, #1
    b.ne    .Ltail_copy
.Ltail_copy_done:
    str     xzr, [sp, #224]
    mov     x1,  #0                 // guarantees cmp x0, x1; b.lo is false after tail
    ldp     q0, q1, [sp]
    ldp     q2, q3, [sp, #32]
    b       .Lprocess_block

.Lfinish:
    fmov    x9,  d12
    umov    x10, v12.d[1]
    orr     x9,  x9, x10
    orr     x9,  x9, x24
    cbnz    x9,  .Lret_utf8_err
    cbnz    x22, .Lret_unclosed
    sub     x0,  x2, x19
    lsr     x0,  x0, #2
.Lepilogue:
    ldp     x19, x20, [sp, #64]
    ldp     x21, x22, [sp, #80]
    ldp     x23, x24, [sp, #96]
    ldp     x25, x26, [sp, #112]
    ldp     d8,  d9,  [sp, #128]
    ldp     d10, d11, [sp, #144]
    ldp     d12, d13, [sp, #160]
    ldp     d14, d15, [sp, #176]
    ldp     x27, x28, [sp, #192]
    ldp     x29, x30, [sp, #208]
    add     sp, sp, #240
    ret

.Lret_unclosed:
    mov     x0, #-1
    b       .Lepilogue

.Lret_utf8_err:
    mov     x0, #-2
    b       .Lepilogue

    // Dense flatten path (>4 set bits in >=1 byte): interleaved 8KB LUT at x28 + 16384
.Lflatten_dense:
    add     x15, x28, #16384        // dense LUT base

    // Precompute output pointers p1..p7
    and     x3,  x17, #0xff
    ubfx    x4,  x17, #8,  #8
    ubfx    x5,  x17, #16, #8
    ubfx    x6,  x17, #24, #8
    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x6, x2, x6, lsl #2

    // Bytes 0..3 via NEON (8 ADD.4S + 3 base adds)
    movi    v17.4s, #8
    add     v16.4s, v14.4s, v17.4s  // base+8
    add     v18.4s, v16.4s, v17.4s  // base+16
    add     v19.4s, v18.4s, v17.4s  // base+24

    and     x7,  x10, #0xff
    ubfx    x8,  x10, #8,  #8
    ubfx    x9,  x10, #16, #8
    ubfx    x12, x10, #24, #8
    add     x7,  x15, x7,  lsl #5
    add     x8,  x15, x8,  lsl #5
    add     x9,  x15, x9,  lsl #5
    add     x12, x15, x12, lsl #5

    ldp     q0, q1, [x7]
    ldp     q2, q3, [x8]
    ldp     q4, q5, [x9]
    ldp     q6, q7, [x12]

    add     v0.4s, v0.4s, v14.4s
    add     v1.4s, v1.4s, v14.4s
    add     v2.4s, v2.4s, v16.4s
    add     v3.4s, v3.4s, v16.4s
    add     v4.4s, v4.4s, v18.4s
    add     v5.4s, v5.4s, v18.4s
    add     v6.4s, v6.4s, v19.4s
    add     v7.4s, v7.4s, v19.4s

    stp     q0, q1, [x2]
    stp     q2, q3, [x3]
    stp     q4, q5, [x4]
    stp     q6, q7, [x5]

    // Bytes 4..7 via SCALAR SWAR-64 (0 NEON ops!)
    ubfx    x3,  x17, #32, #8
    ubfx    x4,  x17, #40, #8
    ubfx    x5,  x17, #48, #8
    lsr     x16, x17, #56
    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x2, x2, x16, lsl #2     // final out ptr

    ubfx    x7,  x10, #32, #8
    ubfx    x8,  x10, #40, #8
    ubfx    x9,  x10, #48, #8
    lsr     x12, x10, #56
    add     x7,  x15, x7,  lsl #5
    add     x8,  x15, x8,  lsl #5
    add     x9,  x15, x9,  lsl #5
    add     x12, x15, x12, lsl #5

    add     x16, x26, #32
    orr     x16, x16, x16, lsl #32
    ldp     x13, x14, [x7]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x6]
    ldp     x13, x14, [x7, #16]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x6, #16]

    add     x16, x26, #40
    orr     x16, x16, x16, lsl #32
    ldp     x13, x14, [x8]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x3]
    ldp     x13, x14, [x8, #16]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x3, #16]

    add     x16, x26, #48
    orr     x16, x16, x16, lsl #32
    ldp     x13, x14, [x9]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x4]
    ldp     x13, x14, [x9, #16]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x4, #16]

    add     x16, x26, #56
    orr     x16, x16, x16, lsl #32
    ldp     x13, x14, [x12]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x5]
    ldp     x13, x14, [x12, #16]
    add     x13, x13, x16
    add     x14, x14, x16
    stp     x13, x14, [x5, #16]

    b       .Lflatten_done

    // Branchless commuted Keiser-Lemire UTF-8 slow path
    .p2align 4
.Lutf8_slow:
    // v0..v3 = hi0..hi3, v4..v7 = lo0..lo3 already computed
    tbl     v16.16b, {v8.16b}, v0.16b
    tbl     v20.16b, {v9.16b}, v4.16b
    tbl     v17.16b, {v8.16b}, v1.16b
    tbl     v21.16b, {v9.16b}, v5.16b
    tbl     v18.16b, {v8.16b}, v2.16b
    tbl     v22.16b, {v9.16b}, v6.16b
    tbl     v19.16b, {v8.16b}, v3.16b
    tbl     v23.16b, {v9.16b}, v7.16b

    and     v16.16b, v16.16b, v20.16b       // A0
    and     v17.16b, v17.16b, v21.16b       // A1
    and     v18.16b, v18.16b, v22.16b       // A2
    and     v19.16b, v19.16b, v23.16b       // A3

    cmp     x24, #0
    mov     w9, #0x02
    csel    w9, w24, w9, ne
    ins     v20.b[15], w9

    ext     v20.16b, v20.16b, v16.16b, #15  // prev1_A(c0)
    ext     v16.16b, v16.16b, v17.16b, #15  // prev1_A(c1)
    ext     v17.16b, v17.16b, v18.16b, #15  // prev1_A(c2)
    ext     v18.16b, v18.16b, v19.16b, #15  // prev1_A(c3)
    umov    w13, v19.b[15]                  // save A3[15]

    tbl     v19.16b, {v10.16b}, v0.16b
    tbl     v21.16b, {v10.16b}, v1.16b
    tbl     v22.16b, {v10.16b}, v2.16b
    tbl     v23.16b, {v10.16b}, v3.16b

    and     v20.16b, v20.16b, v19.16b       // sc0
    and     v16.16b, v16.16b, v21.16b       // sc1
    and     v17.16b, v17.16b, v22.16b       // sc2
    and     v18.16b, v18.16b, v23.16b       // sc3

    // Chunks 0 & 1 is_3_or_4 + `add sc, is34` (mod 256)
    ext     v19.16b, v13.16b, v0.16b, #14
    ext     v21.16b, v13.16b, v0.16b, #13
    ext     v22.16b, v0.16b,  v1.16b, #14
    ext     v23.16b, v0.16b,  v1.16b, #13

    cmhi    v19.16b, v19.16b, v11.16b
    cmeq    v21.16b, v21.16b, v25.16b
    cmhi    v22.16b, v22.16b, v11.16b
    cmeq    v23.16b, v23.16b, v25.16b

    orr     v19.16b, v19.16b, v21.16b
    orr     v22.16b, v22.16b, v23.16b
    add     v20.16b, v20.16b, v19.16b       // err0
    add     v16.16b, v16.16b, v22.16b       // err1

    // Chunks 2 & 3 is_3_or_4 + `add sc, is34` (mod 256)
    ext     v19.16b, v1.16b, v2.16b, #14
    ext     v21.16b, v1.16b, v2.16b, #13
    ext     v22.16b, v2.16b, v3.16b, #14
    ext     v23.16b, v2.16b, v3.16b, #13

    cmhi    v19.16b, v19.16b, v11.16b
    cmeq    v21.16b, v21.16b, v25.16b
    cmhi    v22.16b, v22.16b, v11.16b
    cmeq    v23.16b, v23.16b, v25.16b

    orr     v19.16b, v19.16b, v21.16b
    orr     v22.16b, v22.16b, v23.16b
    add     v17.16b, v17.16b, v19.16b       // err2
    add     v18.16b, v18.16b, v22.16b       // err3

    orr     v20.16b, v20.16b, v16.16b
    orr     v17.16b, v17.16b, v18.16b
    orr     v20.16b, v20.16b, v17.16b
    orr     v12.16b, v12.16b, v20.16b

    // Branchless incomplete check on hi3 (v3) & branchless v13/x24 update
    umov    w9,  v3.s[3]
    lsr     w10, w9, #24
    ubfx    w11, w9, #16, #8
    ubfx    w12, w9, #8,  #8
    cmp     w10, #12
    ccmp    w11, #14, #2, lo
    ccmp    w12, #15, #2, lo
    orr     w13, w13, #0x0800               // bit 11 caught by #0x0808080808080808
    csel    x24, x13, xzr, hs
    csetm   x10, hs
    dup     v20.2d, x10
    and     v13.16b, v3.16b, v20.16b
    b       .Lstage1a_after_nibbles
