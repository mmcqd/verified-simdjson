// Verified simdjson Stage 1A: 64-byte NEON structural block scanner.
//
// C signature (AAPCS64 / Darwin ARM64):
//   typedef struct { uint64_t structurals; uint64_t next_state; } stage1_block_res_t;
//   stage1_block_res_t simdjson_stage1_block(const uint8_t *buf, uint64_t state);
//
// Inputs:
//   x0 = buf   (64 readable bytes)
//   x1 = state (bit 0: prev_escaped, bit 1: prev_in_string, bit 2: prev_was_scalar)
//
// Outputs:
//   x0 = 64-bit structural bitmask (ops outside strings | opening quotes | pseudo-scalar starts)
//   x1 = next_state (bit 0: escaped, bit 1: in_string, bit 2: prev_was_scalar)
//
// Zero relocations, zero stack usage, preserves x18 and all callee-saved registers.
    .text
    .p2align 2
    .globl _simdjson_stage1_block
_simdjson_stage1_block:
    // Load 64 input bytes into v0..v3 using 2x LDP Q
    ldp     q0, q1, [x0]
    ldp     q2, q3, [x0, #32]

    // Materialize NEON constants in caller-saved registers (0 relocations, 0 .rodata):
    //   v24 = bit_mask {0x01,0x02,0x04,0x08,0x10,0x20,0x40,0x80} x 2
    //   v25 = 0x22 ('"') splat
    //   v26 = 0x5c ('\\') splat
    //   v27 = 0x0f (low-nibble mask)
    //   v28 = low_tbl  {08,00,00,00,00,00,00,00, 00,10,12,04,01,14,00,00}
    //   v29 = high_tbl {10,00,09,02,00,04,00,04, 00,00,00,00,00,00,00,00}
    //   v30 = 0x07 (op mask)
    movz    x9, #0x0201
    movk    x9, #0x0804, lsl #16
    movk    x9, #0x2010, lsl #32
    movk    x9, #0x8040, lsl #48
    dup     v24.2d, x9

    movi    v25.16b, #0x22
    movi    v26.16b, #0x5c
    movi    v27.16b, #0x0f
    movi    v30.16b, #0x07

    movz    x9, #0x0008
    fmov    d28, x9
    movz    x10, #0x1000
    movk    x10, #0x0412, lsl #16
    movk    x10, #0x1401, lsl #32
    ins     v28.d[1], x10

    movz    x9, #0x0010
    movk    x9, #0x0209, lsl #16
    movk    x9, #0x0400, lsl #32
    movk    x9, #0x0400, lsl #48
    fmov    d29, x9

    // 1. Quotes (0x22) -> v4..v7, Backslashes (0x5c) -> v16..v19
    cmeq    v4.16b, v0.16b, v25.16b
    cmeq    v5.16b, v1.16b, v25.16b
    cmeq    v6.16b, v2.16b, v25.16b
    cmeq    v7.16b, v3.16b, v25.16b

    cmeq    v16.16b, v0.16b, v26.16b
    cmeq    v17.16b, v1.16b, v26.16b
    cmeq    v18.16b, v2.16b, v26.16b
    cmeq    v19.16b, v3.16b, v26.16b

    // 2. Pack quotes (low 64b) + backslashes (high 64b) into v4 via neon_movemask_bulk
    and     v4.16b, v4.16b, v24.16b
    and     v5.16b, v5.16b, v24.16b
    and     v6.16b, v6.16b, v24.16b
    and     v7.16b, v7.16b, v24.16b
    and     v16.16b, v16.16b, v24.16b
    and     v17.16b, v17.16b, v24.16b
    and     v18.16b, v18.16b, v24.16b
    and     v19.16b, v19.16b, v24.16b

    addp    v4.16b, v4.16b, v5.16b
    addp    v6.16b, v6.16b, v7.16b
    addp    v16.16b, v16.16b, v17.16b
    addp    v18.16b, v18.16b, v19.16b

    addp    v4.16b, v4.16b, v6.16b
    addp    v16.16b, v16.16b, v18.16b
    addp    v4.16b, v4.16b, v16.16b

    fmov    x2, d4                  // x2 = raw_quotes
    umov    x3, v4.d[1]             // x3 = backslashes

    // 3. Dual-nibble TBL classification for op (0x07) and sep = op|ws (cls != 0)
    and     v4.16b, v0.16b, v27.16b
    and     v5.16b, v1.16b, v27.16b
    and     v6.16b, v2.16b, v27.16b
    and     v7.16b, v3.16b, v27.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

    tbl     v4.16b, {v28.16b}, v4.16b
    tbl     v5.16b, {v28.16b}, v5.16b
    tbl     v6.16b, {v28.16b}, v6.16b
    tbl     v7.16b, {v28.16b}, v7.16b

    tbl     v0.16b, {v29.16b}, v0.16b
    tbl     v1.16b, {v29.16b}, v1.16b
    tbl     v2.16b, {v29.16b}, v2.16b
    tbl     v3.16b, {v29.16b}, v3.16b

    and     v0.16b, v0.16b, v4.16b  // cls0
    and     v1.16b, v1.16b, v5.16b  // cls1
    and     v2.16b, v2.16b, v6.16b  // cls2
    and     v3.16b, v3.16b, v7.16b  // cls3

    // op mask -> v4..v7, sep (= op | ws) mask -> v16..v19
    cmtst   v4.16b, v0.16b, v30.16b
    cmtst   v5.16b, v1.16b, v30.16b
    cmtst   v6.16b, v2.16b, v30.16b
    cmtst   v7.16b, v3.16b, v30.16b

    cmtst   v16.16b, v0.16b, v0.16b
    cmtst   v17.16b, v1.16b, v1.16b
    cmtst   v18.16b, v2.16b, v2.16b
    cmtst   v19.16b, v3.16b, v3.16b

    // Pack op (low 64b) + sep (high 64b) into v4
    and     v4.16b, v4.16b, v24.16b
    and     v5.16b, v5.16b, v24.16b
    and     v6.16b, v6.16b, v24.16b
    and     v7.16b, v7.16b, v24.16b
    and     v16.16b, v16.16b, v24.16b
    and     v17.16b, v17.16b, v24.16b
    and     v18.16b, v18.16b, v24.16b
    and     v19.16b, v19.16b, v24.16b

    addp    v4.16b, v4.16b, v5.16b
    addp    v6.16b, v6.16b, v7.16b
    addp    v16.16b, v16.16b, v17.16b
    addp    v18.16b, v18.16b, v19.16b

    addp    v4.16b, v4.16b, v6.16b
    addp    v16.16b, v16.16b, v18.16b
    addp    v4.16b, v4.16b, v16.16b

    fmov    x4, d4                  // x4 = op
    umov    x5, v4.d[1]             // x5 = sep (op | ws)

    // 4. Branchless 64-bit backslash escape carry-chain (10 scalar ops)
    //    x3 = backslashes, prev_esc = x1 & 1
    and     x6, x1, #1              // x6 = prev_esc (0 or 1)
    bic     x7, x3, x6              // b = bs & ~prev_esc
    bic     x8, x7, x7, lsl #1      // starts = b & ~(b << 1)
    and     x9, x8, #0x5555555555555555
    add     x9, x9, x7              // sum = even_starts + b
    eor     x10, x9, x7             // sum ^ b
    and     x11, x9, x7             // odd_body = sum & b
    and     x10, x10, #0xaaaaaaaaaaaaaaaa
    and     x12, x11, #0xaaaaaaaaaaaaaaaa
    orr     x10, x10, x12, lsl #1
    orr     x10, x10, x6            // x10 = escaped
    lsr     x6, x11, #63            // x6 = next_esc (0 or 1)

    // 5. Unescaped quotes -> PMULL prefixXor -> in_string
    bic     x2, x2, x10             // x2 = real_quotes = raw_quotes & ~escaped
    fmov    d0, x2
    movi    d1, #0xffffffffffffffff
    pmull   v0.1q, v0.1d, v1.1d
    fmov    x7, d0                  // x7 = prefixXor(real_quotes)

    lsl     x8, x1, #62
    asr     x8, x8, #63             // x8 = prev_in_string ? -1 : 0
    eor     x7, x7, x8              // x7 = in_string (1 on opening quote & interior, 0 on closing quote & outside)

    // 6. Combine into final 64-bit structurals mask + next_state
    //    scalar = ~(in_string | real_quotes | sep)
    //    pseudo = scalar & ~((scalar << 1) | prev_was_scalar)
    //    structurals = (op & ~in_string) | (real_quotes & in_string) | pseudo
    orr     x8, x7, x2              // in_string | real_quotes
    orr     x8, x8, x5              // in_string | real_quotes | sep
    mvn     x8, x8                  // x8 = scalar

    ubfx    x9, x1, #2, #1          // x9 = prev_was_scalar (0 or 1)
    orr     x9, x9, x8, lsl #1      // follows_scalar = (scalar << 1) | prev_was_scalar
    bic     x9, x8, x9              // x9 = pseudo_scalar_starts

    bic     x10, x4, x7             // op & ~in_string
    and     x11, x2, x7             // real_quotes & in_string (opening quotes)
    orr     x0, x10, x11
    orr     x0, x0, x9              // x0 = structurals

    // Pack next_state: bit 0 = next_esc (x6), bit 1 = in_string[63], bit 2 = scalar[63]
    lsr     x7, x7, #63
    lsr     x8, x8, #63
    orr     x1, x6, x7, lsl #1
    orr     x1, x1, x8, lsl #2
    ret
