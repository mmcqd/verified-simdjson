// x5_nobs_2mask: Sticky 3-mode Stage 1A + Stage 1B
//   Mode 0 (.Lmain_loop):       ASCII + no-backslash -> 2-mask Stage 1A (52 NEON ops! 0 escape chain!)
//   Mode 1 (.Lbs_loop):         3-mask Stage 1A (baseline, entered on first backslash, 0 mispredicts on synthetic)
//   Mode 2 (.Lutf8_nobs_loop):  UTF-8 + no-backslash -> 2-mask Stage 1A + bidir8 CTZ (0 NEON ops for flatten!)
//                               (falls back to Mode 1 if a backslash is ever seen!)

    .text
    .p2align 4
    .globl _simdjson_stage1_lut
_simdjson_stage1_lut:
    sub     sp, sp, #304
    stp     x19, x20, [sp, #128]
    stp     x21, x22, [sp, #144]
    stp     x23, x24, [sp, #160]
    stp     x25, x26, [sp, #176]
    stp     d8,  d9,  [sp, #192]
    stp     d10, d11, [sp, #208]
    stp     d12, d13, [sp, #224]
    stp     d14, d15, [sp, #240]
    stp     x27, x28, [sp, #256]
    stp     x29, x30, [sp, #272]

    ldr     x9, [x4]
    stp     x9, x4, [sp, #32]
    mov     x9, #-1
    str     x9, [x4, #8]
    mov     x9, #2
    stp     x9, x0, [sp, #48]           // streak threshold N, start of this stay in Mode 0
    cbz     x1, .Lret_zero
    mov     x28, x3                 // lut_c0 (+0)
    add     x27, x28, #4096         // lut_c1 (+8)
    add     x30, x28, #8192         // lut_c2 (+16)
    add     x20, x28, #12288        // lut_c3 (+24)

    str     x2, [sp, #296]          // out_base
    mov     x19, #0                 // streak of blocks that did not need the current mode
    mov     x21, #0                 // prev_esc (bit 0)
    mov     x22, #0                 // prev_in_str (0 or -1)
    mov     x23, #0                 // prev_scalar (bit 0)
    mov     x24, #0                 // utf8_prev_inc (0 or 0x8000 | A3[15])
    orr     x25, xzr, #0x0303030303030303
    orr     x29, xzr, #0x0101010101010101

    and     x13, x1, #63            // tail_rem = len & 63
    str     x13, [sp, #288]
    ldr     x26, [sp, #32]          // bitmap cursor
    stp     xzr, xzr, [sp]
    stp     xzr, xzr, [sp, #16]
    mov     x16, #0
    bic     x4,  x1, #63            // full_bytes = len & ~63
    add     x1,  x0, x4             // end_ptr = buf + full_bytes

    // UTF-8 Keiser-Lemire LUTs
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

    movi    v11.16b, #0x0d
    movi    v12.16b, #0             // utf8_err_vec
    movi    v13.16b, #0             // utf8_prev_hi
    mov     w9, #-256
    dup     v14.4s, w9
    mov     w9, #-224
    dup     v15.4s, w9

    movz    x9, #0x0201
    movk    x9, #0x0804, lsl #16
    movk    x9, #0x2010, lsl #32
    movk    x9, #0x8040, lsl #48
    dup     v24.2d, x9

    movi    v25.16b, #0x0f
    movi    v28.16b, #0x1f          // M0: ws | op
    movi    v29.16b, #0x3c          // M1 (no-bs): op | quote  (becomes 0x5c in bs_loop)
    movi    v30.4s,  #64            // Mode 0 stride = 64 (becomes 0x60 in Mode 1)
    movi    d31, #0xffffffffffffffff

    // v26: low_tbl with bit 7 set on all entries (passes bit 7 from high_tbl)
    movz    x9, #0x8082
    movk    x9, #0x80a0, lsl #16
    movk    x9, #0x8080, lsl #32
    movk    x9, #0x8080, lsl #48
    fmov    d26, x9
    movz    x10, #0x8180
    movk    x10, #0x9089, lsl #16
    movk    x10, #0x91c4, lsl #32
    movk    x10, #0x8080, lsl #48
    ins     v26.d[1], x10

    // v27: high_tbl with bit 7 = 0x80 on lanes 8..15 (non-ASCII!)
    movz    x9, #0x0001
    movk    x9, #0x0826, lsl #16
    movk    x9, #0x5000, lsl #32
    movk    x9, #0x1000, lsl #48
    fmov    d27, x9
    orr     x10, xzr, #0x8080808080808080
    ins     v27.d[1], x10

    cmp     x0, x1
    b.hs    .Ltail_check_nobs

// =========================================================================
// MODE 0: ASCII + NO-BACKSLASH LOOP (52 NEON ops Stage 1A!)
// =========================================================================
    .p2align 4
.Lmain_loop:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

.Lprocess_nobs:
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

    tbl     v20.16b, {v26.16b}, v4.16b
    tbl     v21.16b, {v26.16b}, v5.16b
    tbl     v22.16b, {v26.16b}, v6.16b
    tbl     v23.16b, {v26.16b}, v7.16b

    tbl     v16.16b, {v27.16b}, v0.16b
    tbl     v17.16b, {v27.16b}, v1.16b
    tbl     v18.16b, {v27.16b}, v2.16b
    tbl     v19.16b, {v27.16b}, v3.16b

    and     v16.16b, v16.16b, v20.16b
    and     v17.16b, v17.16b, v21.16b
    and     v18.16b, v18.16b, v22.16b
    and     v19.16b, v19.16b, v23.16b

    // Combined non-ASCII (bit 7) + backslash (bit 6) check!
    orr     v20.16b, v16.16b, v17.16b
    orr     v21.16b, v18.16b, v19.16b
    orr     v20.16b, v20.16b, v21.16b
    fmov    x15, d20
    umov    x14, v20.d[1]
    orr     x15, x15, x14
    orr     x15, x15, x24
    tst     x15, #0xc0c0c0c0c0c0c0c0
    b.ne    .Lnobs_slow

.Lnobs_2mask:
    str     xzr, [x26], #8              // no backslash in this block
    cmtst   v4.16b,  v16.16b, v28.16b   // M0 = ws | op
    cmtst   v5.16b,  v17.16b, v28.16b
    cmtst   v6.16b,  v18.16b, v28.16b
    cmtst   v7.16b,  v19.16b, v28.16b

    cmtst   v0.16b,  v16.16b, v29.16b   // M1 = op | quote
    cmtst   v1.16b,  v17.16b, v29.16b
    cmtst   v2.16b,  v18.16b, v29.16b
    cmtst   v3.16b,  v19.16b, v29.16b

    and     v4.16b,  v4.16b,  v24.16b
    and     v5.16b,  v5.16b,  v24.16b
    and     v6.16b,  v6.16b,  v24.16b
    and     v7.16b,  v7.16b,  v24.16b
    and     v0.16b,  v0.16b,  v24.16b
    and     v1.16b,  v1.16b,  v24.16b
    and     v2.16b,  v2.16b,  v24.16b
    and     v3.16b,  v3.16b,  v24.16b

    addp    v4.16b,  v4.16b,  v5.16b
    addp    v6.16b,  v6.16b,  v7.16b
    addp    v0.16b,  v0.16b,  v1.16b
    addp    v2.16b,  v2.16b,  v3.16b

    addp    v4.16b,  v4.16b,  v6.16b
    addp    v0.16b,  v0.16b,  v2.16b
    addp    v4.16b,  v4.16b,  v0.16b

    fmov    x6,  d4                     // M0 = sep
    umov    x14, v4.d[1]                // M1 = op | quote

    and     x5, x6,  x14                // op
    bic     x3, x14, x6                 // real_quotes

    fmov    d0, x3
    pmull   v0.1q, v0.1d, v31.1d
    fmov    x7, d0
    eor     x7, x7, x22
    asr     x22, x7, #63

    orr     x8, x7, x3
    orr     x8, x8, x6
    mvn     x8, x8
    orr     x9, x23, x8, lsl #1
    bic     x9, x8, x9
    lsr     x23, x8, #63

    bic     x10, x5, x7
    orr     x10, x10, x3
    orr     x10, x10, x9

    ldr     x14, [sp, x16]
    str     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    mov     x10, x14
    // Stage 1B (Mode 0)
    lsr     x9,  x10, #1
    and     x9,  x9,  #0x5555555555555555
    sub     x11, x10, x9
    lsr     x9,  x11, #2
    and     x9,  x9,  #0x3333333333333333
    and     x11, x11, #0x3333333333333333
    add     x11, x11, x9
    add     x11, x11, x11, lsr #4
    and     x11, x11, #0x0f0f0f0f0f0f0f0f

    add     x9, x11, x25
    tst     x9, #0x0808080808080808
    b.ne    .Lnobs_flatten_dense

.Lnobs_flatten_fast:
    mul     x17, x11, x29

    and     x3,  x10, #0xff
    ubfx    x4,  x10, #8,  #8
    ubfx    x5,  x10, #16, #8
    ubfx    x6,  x10, #24, #8
    ubfx    x7,  x10, #32, #8
    ubfx    x8,  x10, #40, #8
    ubfx    x9,  x10, #48, #8
    lsr     x12, x10, #56

    ldr     q0, [x28, x3,  lsl #4]
    ldr     q1, [x27, x4,  lsl #4]
    ldr     q2, [x30, x5,  lsl #4]
    ldr     q3, [x20, x6,  lsl #4]
    ldr     q4, [x28, x7,  lsl #4]
    ldr     q5, [x27, x8,  lsl #4]
    ldr     q6, [x30, x9,  lsl #4]
    ldr     q7, [x20, x12, lsl #4]

    add     v0.4s, v0.4s, v14.4s
    add     v1.4s, v1.4s, v14.4s
    add     v2.4s, v2.4s, v14.4s
    add     v3.4s, v3.4s, v14.4s
    add     v4.4s, v4.4s, v15.4s
    add     v5.4s, v5.4s, v15.4s
    add     v6.4s, v6.4s, v15.4s
    add     v7.4s, v7.4s, v15.4s

    and     x3,  x17, #0xff
    ubfx    x4,  x17, #8,  #8
    ubfx    x5,  x17, #16, #8
    ubfx    x6,  x17, #24, #8
    ubfx    x7,  x17, #32, #8
    ubfx    x8,  x17, #40, #8
    ubfx    x9,  x17, #48, #8
    lsr     x12, x17, #56

    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x6, x2, x6, lsl #2
    add     x7, x2, x7, lsl #2
    add     x8, x2, x8, lsl #2
    add     x9, x2, x9, lsl #2

    str     q0, [x2]
    str     q1, [x3]
    str     q2, [x4]
    str     q3, [x5]
    str     q4, [x6]
    str     q5, [x7]
    str     q6, [x8]
    str     q7, [x9]

    add     x2, x2, x12, lsl #2

.Lnobs_flatten_done:
    add     v14.4s, v14.4s, v30.4s
    add     v15.4s, v15.4s, v30.4s
    cmp     x0, x1
    b.lo    .Lmain_loop

.Ltail_check_nobs:
    ldr     x4, [sp, #288]
    cbz     x4, .Ldrain_ring
    movi    v0.16b, #0x20
    stp     q0, q0, [sp, #64]
    stp     q0, q0, [sp, #96]
    add     x3, sp, #64
.Ltail_copy_nobs:
    ldrb    w5, [x0], #1
    strb    w5, [x3], #1
    subs    x4, x4, #1
    b.ne    .Ltail_copy_nobs
    str     xzr, [sp, #288]
    mov     x1, #0
    ldp     q0, q1, [sp, #64]
    ldp     q2, q3, [sp, #96]
    b       .Lprocess_nobs

    .p2align 4
.Lnobs_flatten_dense:
    add     x17, x28, #16384
    mov     v16.16b, v14.16b
    movi    v17.4s, #8
    .macro LUT_DENSE_M shift, cshift
        .if \shift == 0
            and     x3, x10, #0xff
        .else
            ubfx    x3, x10, #\shift, #8
        .endif
        add     x4, x17, x3, lsl #5
        ldp     q0, q1, [x4]
        add     v0.4s, v0.4s, v16.4s
        add     v1.4s, v1.4s, v16.4s
        stp     q0, q1, [x2]
        .if \cshift == 0
            and     x5, x11, #0xff
        .else
            ubfx    x5, x11, #\cshift, #8
        .endif
        add     x2, x2, x5, lsl #2
        .if \shift < 56
            add     v16.4s, v16.4s, v17.4s
        .endif
    .endm
    LUT_DENSE_M 0, 0
    LUT_DENSE_M 8, 8
    LUT_DENSE_M 16, 16
    LUT_DENSE_M 24, 24
    LUT_DENSE_M 32, 32
    LUT_DENSE_M 40, 40
    LUT_DENSE_M 48, 48
    LUT_DENSE_M 56, 56
    b       .Lnobs_flatten_done

// Dispatch from Mode 0 when bit 7 (non-ASCII | prev_inc) or bit 6 (backslash) is set
.Lnobs_slow:
    ldp     x9, x10, [sp, #48]
    sub     x10, x0, x10
    mov     x11, #2
    lsl     x9, x9, #1
    mov     x12, #64
    cmp     x9, x12
    csel    x9, x9, x12, lo             // min(N << SHIFT, NMAX)
    cmp     x10, #576
    csel    x9, x9, x11, lo             // a short stay: back off; a long one: reset
    str     x9, [sp, #48]
    // v0..v3 = hi, v4..v7 = lo, v16..v19 = cls
    tst     x15, #0x8080808080808080
    b.ne    .Lenter_utf8_nobs
    // Otherwise: pure ASCII with backslash -> switch to Mode 1 (.Lbs_loop)
    fmov    w9, s14
    add     w9, w9, #256
    ldr     x11, [sp, #40]
    ldr     x10, [x11, #8]
    cmp     x10, x9
    csel    x10, x10, x9, lo
    str     x10, [x11, #8]              // bs_start = min(bs_start, this block's offset)
    mov     x19, #0
    movi    v29.16b, #0x5c          // M1 = op | bs
    movi    v30.16b, #0x60          // M2 = quote | bs
    movi    v11.4s,  #64            // Mode 1 stride = 64
    // Copy cls from v16..v19 into v0..v3 so we can jump straight into .Lbs_3mask
    mov     v0.16b, v16.16b
    mov     v1.16b, v17.16b
    mov     v2.16b, v18.16b
    mov     v3.16b, v19.16b
    b       .Lbs_3mask

// =========================================================================
// MODE 2: UTF-8 + NO-BACKSLASH LOOP (UTF-8 + 2-mask Stage 1A + bidir8 CTZ!)
// =========================================================================
.Lenter_utf8_nobs:
    fmov    w26, s14
    sxtw    x26, w26
    cmp     x24, #0
    mov     w9, #0x02
    csel    w9, w24, w9, ne
    ins     v30.b[15], w9
    // v0..v3 = hi, v4..v7 = lo are already computed; run UTF-8 then cls -> 2-mask!
    b       .Lutf8_nobs_do_utf8

    .p2align 4
.Lutf8_nobs_loop:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

.Lprocess_utf8_nobs:
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

.Lutf8_nobs_do_utf8:
    // Commuted Keiser-Lemire UTF-8 (with mov v13, v3 saving 2 NEON ops!)
    tbl     v16.16b, {v8.16b}, v0.16b
    tbl     v20.16b, {v9.16b}, v4.16b
    tbl     v17.16b, {v8.16b}, v1.16b
    tbl     v21.16b, {v9.16b}, v5.16b
    tbl     v18.16b, {v8.16b}, v2.16b
    tbl     v22.16b, {v9.16b}, v6.16b
    tbl     v19.16b, {v8.16b}, v3.16b
    tbl     v23.16b, {v9.16b}, v7.16b

    and     v16.16b, v16.16b, v20.16b
    and     v17.16b, v17.16b, v21.16b
    and     v18.16b, v18.16b, v22.16b
    and     v19.16b, v19.16b, v23.16b

    ext     v20.16b, v30.16b, v16.16b, #15
    ext     v16.16b, v16.16b, v17.16b, #15
    ext     v17.16b, v17.16b, v18.16b, #15
    ext     v18.16b, v18.16b, v19.16b, #15
    mov     v30.16b, v19.16b

    tbl     v19.16b, {v10.16b}, v0.16b
    tbl     v21.16b, {v10.16b}, v1.16b
    tbl     v22.16b, {v10.16b}, v2.16b
    tbl     v23.16b, {v10.16b}, v3.16b

    and     v20.16b, v20.16b, v19.16b
    and     v16.16b, v16.16b, v21.16b
    and     v17.16b, v17.16b, v22.16b
    and     v18.16b, v18.16b, v23.16b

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
    add     v20.16b, v20.16b, v19.16b
    add     v16.16b, v16.16b, v22.16b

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
    add     v17.16b, v17.16b, v19.16b
    add     v18.16b, v18.16b, v22.16b

    orr     v20.16b, v20.16b, v16.16b
    orr     v17.16b, v17.16b, v18.16b
    orr     v20.16b, v20.16b, v17.16b
    orr     v12.16b, v12.16b, v20.16b

    mov     v13.16b, v3.16b


    // Stage 1A cls (v0..v3 = hi, v4..v7 = lo)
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

    // Check ONLY backslash (bit 6 = 0x40) on cls!
    orr     v20.16b, v0.16b, v1.16b
    orr     v21.16b, v2.16b, v3.16b
    orr     v20.16b, v20.16b, v21.16b
    fmov    x15, d20
    umov    x14, v20.d[1]
    orr     x15, x15, x14
    tst     x15, #0x4040404040404040
    b.ne    .Lutf8_switch_to_bs
    ldr     x9, [sp, #32]
    add     x9, x9, x26, asr #3
    str     xzr, [x9, #32]              // bitmap[(x26 + 256) / 64] = 0
    tst     x15, #0x8080808080808080
    csinc   x19, xzr, x19, ne           // streak of pure-ASCII blocks

    // 2-mask Stage 1A!
    cmtst   v4.16b,  v0.16b, v28.16b
    cmtst   v5.16b,  v1.16b, v28.16b
    cmtst   v6.16b,  v2.16b, v28.16b
    cmtst   v7.16b,  v3.16b, v28.16b

    cmtst   v16.16b, v0.16b, v29.16b
    cmtst   v17.16b, v1.16b, v29.16b
    cmtst   v18.16b, v2.16b, v29.16b
    cmtst   v19.16b, v3.16b, v29.16b

    and     v4.16b,  v4.16b,  v24.16b
    and     v5.16b,  v5.16b,  v24.16b
    and     v6.16b,  v6.16b,  v24.16b
    and     v7.16b,  v7.16b,  v24.16b
    and     v16.16b, v16.16b, v24.16b
    and     v17.16b, v17.16b, v24.16b
    and     v18.16b, v18.16b, v24.16b
    and     v19.16b, v19.16b, v24.16b

    addp    v4.16b,  v4.16b,  v5.16b
    addp    v6.16b,  v6.16b,  v7.16b
    addp    v16.16b, v16.16b, v17.16b
    addp    v18.16b, v18.16b, v19.16b

    addp    v4.16b,  v4.16b,  v6.16b
    addp    v16.16b, v16.16b, v18.16b
    addp    v4.16b,  v4.16b,  v16.16b

    fmov    x6,  d4
    umov    x14, v4.d[1]

    and     x5, x6,  x14
    bic     x3, x14, x6

    fmov    d0, x3
    pmull   v0.1q, v0.1d, v31.1d
    fmov    x7, d0
    eor     x7, x7, x22
    asr     x22, x7, #63

    orr     x8, x7, x3
    orr     x8, x8, x6
    mvn     x8, x8
    orr     x9, x23, x8, lsl #1
    bic     x9, x8, x9
    lsr     x23, x8, #63

    bic     x10, x5, x7
    orr     x10, x10, x3
    orr     x10, x10, x9

    ldr     x14, [sp, x16]
    str     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    mov     x10, x14
    // Stage 1B in UTF-8 mode: Pure-scalar SWAR popcount + Branchless Bidir8 CTZ (ZERO NEON ops!)
    lsr     x9, x10, #1
    and     x9, x9, #0x5555555555555555
    sub     x11, x10, x9
    lsr     x9, x11, #2
    and     x9, x9, #0x3333333333333333
    and     x11, x11, #0x3333333333333333
    add     x11, x11, x9
    add     x11, x11, x11, lsr #4
    and     x11, x11, #0x0f0f0f0f0f0f0f0f
    mul     x17, x11, x29
    lsr     x15, x17, #56           // total popcount
    cmp     x15, #8
    b.hi    .Lutf8_flatten_gt8

    // Bidir8 CTZ (0 NEON ops, 0 LUT loads, 4 STP W!)
    mov     x3, #4
    cmp     x15, #4
    csel    x3, x15, x3, hi
    add     x4, x2, x3, lsl #2
    rbit    x5, x10

    sub     x6, x5, #1
    bic     x7, x5, x6
    and     x5, x5, x6
    clz     x7, x7
    add     w8, w26, w7
    sub     x6, x5, #1
    bic     x7, x5, x6
    and     x5, x5, x6
    clz     x7, x7
    add     w9, w26, w7
    stp     w9, w8, [x4, #-8]

    sub     x6, x5, #1
    bic     x7, x5, x6
    and     x5, x5, x6
    clz     x7, x7
    add     w8, w26, w7
    sub     x6, x5, #1
    bic     x7, x5, x6
    clz     x7, x7
    add     w9, w26, w7
    stp     w9, w8, [x4, #-16]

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

.Lutf8_nobs_done:
    add     x26, x26, #64           // 0 NEON ops! (recompute v14/v15 ONLY if >8 or switching mode)
    ldr     x13, [sp, #48]
    cmp     x19, x13
    b.ge    .Lutf8_to_mode0
    cmp     x0, x1
    b.lo    .Lutf8_nobs_loop

.Ltail_check_utf8:
    ldr     x4, [sp, #288]
    cbz     x4, .Ldrain_ring_sync
    movi    v0.16b, #0x20
    stp     q0, q0, [sp, #64]
    stp     q0, q0, [sp, #96]
    add     x3, sp, #64
.Ltail_copy_utf8:
    ldrb    w5, [x0], #1
    strb    w5, [x3], #1
    subs    x4, x4, #1
    b.ne    .Ltail_copy_utf8
    str     xzr, [sp, #288]
    mov     x1, #0
    ldp     q0, q1, [sp, #64]
    ldp     q2, q3, [sp, #96]
    b       .Lprocess_utf8_nobs

.Lutf8_to_mode0:
    dup     v14.4s, w26
    add     w12, w26, #32
    dup     v15.4s, w12
    mov     x24, #0
    movi    v30.4s,  #64            // Mode 0 stride (v30 held the UTF-8 carry)
    ldr     x9, [sp, #32]
    add     x26, x9, x26, asr #3
    add     x26, x26, #32           // bitmap cursor for the next block
    mov     x19, #0
    str     x0, [sp, #56]
    cmp     x0, x1
    b.lo    .Lmain_loop
    b       .Ltail_check_nobs

.Lutf8_flatten_gt8:
    // Sync v14/v15 from x26 and use LUT fast/dense
    dup     v14.4s, w26
    add     w12, w26, #32
    dup     v15.4s, w12
    add     x9, x11, x25
    tst     x9, #0x0808080808080808
    b.ne    .Lutf8_flatten_dense

    and     x3,  x10, #0xff
    ubfx    x4,  x10, #8,  #8
    ubfx    x5,  x10, #16, #8
    ubfx    x6,  x10, #24, #8
    ubfx    x7,  x10, #32, #8
    ubfx    x8,  x10, #40, #8
    ubfx    x9,  x10, #48, #8
    lsr     x12, x10, #56
    ldr     q0, [x28, x3,  lsl #4]
    ldr     q1, [x27, x4,  lsl #4]
    ldr     q2, [x30, x5,  lsl #4]
    ldr     q3, [x20, x6,  lsl #4]
    ldr     q4, [x28, x7,  lsl #4]
    ldr     q5, [x27, x8,  lsl #4]
    ldr     q6, [x30, x9,  lsl #4]
    ldr     q7, [x20, x12, lsl #4]
    add     v0.4s, v0.4s, v14.4s
    add     v1.4s, v1.4s, v14.4s
    add     v2.4s, v2.4s, v14.4s
    add     v3.4s, v3.4s, v14.4s
    add     v4.4s, v4.4s, v15.4s
    add     v5.4s, v5.4s, v15.4s
    add     v6.4s, v6.4s, v15.4s
    add     v7.4s, v7.4s, v15.4s
    and     x3,  x17, #0xff
    ubfx    x4,  x17, #8,  #8
    ubfx    x5,  x17, #16, #8
    ubfx    x6,  x17, #24, #8
    ubfx    x7,  x17, #32, #8
    ubfx    x8,  x17, #40, #8
    ubfx    x9,  x17, #48, #8
    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x6, x2, x6, lsl #2
    add     x7, x2, x7, lsl #2
    add     x8, x2, x8, lsl #2
    add     x9, x2, x9, lsl #2
    str     q0, [x2]
    str     q1, [x3]
    str     q2, [x4]
    str     q3, [x5]
    str     q4, [x6]
    str     q5, [x7]
    str     q6, [x8]
    str     q7, [x9]
    add     x2, x2, x15, lsl #2
    b       .Lutf8_nobs_done

.Lutf8_flatten_dense:
    add     x17, x28, #16384
    mov     v16.16b, v14.16b
    movi    v17.4s, #8
    LUT_DENSE_M 0, 0
    LUT_DENSE_M 8, 8
    LUT_DENSE_M 16, 16
    LUT_DENSE_M 24, 24
    LUT_DENSE_M 32, 32
    LUT_DENSE_M 40, 40
    LUT_DENSE_M 48, 48
    LUT_DENSE_M 56, 56
    b       .Lutf8_nobs_done

.Lutf8_switch_to_bs:
    umov    w13, v30.b[15]
    umov    w9,  v13.s[3]
    lsr     w10, w9, #24
    ubfx    w11, w9, #16, #8
    ubfx    w12, w9, #8,  #8
    cmp     w10, #12
    ccmp    w11, #14, #2, lo
    ccmp    w12, #15, #2, lo
    orr     x13, x13, #0x8000
    csel    x24, x13, xzr, hs
    // Sync v14/v15 from x26 FIRST, then x26 becomes the bitmap cursor; jump into Mode 1 3-mask
    add     w9, w26, #256
    dup     v14.4s, w26
    add     w12, w26, #32
    dup     v15.4s, w12
    ldr     x26, [sp, #32]
    add     x26, x26, x9, lsr #3
    ldr     x11, [sp, #40]
    ldr     x10, [x11, #8]
    cmp     x10, x9
    csel    x10, x10, x9, lo
    str     x10, [x11, #8]              // bs_start = min(bs_start, this block's offset)
    mov     x19, #0
    movi    v29.16b, #0x5c
    movi    v30.16b, #0x60
    movi    v11.4s,  #64
    b       .Lbs_3mask

// =========================================================================
// MODE 1: FULL 3-MASK LOOP (handles arbitrary backslashes + UTF-8)
// =========================================================================
    .p2align 4
.Lbs_loop:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

.Lprocess_bs:
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

    orr     v20.16b, v0.16b, v1.16b
    orr     v21.16b, v2.16b, v3.16b
    orr     v20.16b, v20.16b, v21.16b
    fmov    x15, d20
    umov    x14, v20.d[1]
    orr     x15, x15, x14
    orr     x15, x15, x24
    tst     x15, #0x8888888888888888    // catches hi bit 3 (0x08) AND x24 bit 15 (0x8000)!
    b.ne    .Lbs_utf8_slow

.Lbs_after_nibbles:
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

.Lbs_3mask:
    cmtst   v4.16b,  v0.16b, v28.16b
    cmtst   v5.16b,  v1.16b, v28.16b
    cmtst   v6.16b,  v2.16b, v28.16b
    cmtst   v7.16b,  v3.16b, v28.16b

    cmtst   v16.16b, v0.16b, v29.16b
    cmtst   v17.16b, v1.16b, v29.16b
    cmtst   v18.16b, v2.16b, v29.16b
    cmtst   v19.16b, v3.16b, v29.16b

    cmtst   v20.16b, v0.16b, v30.16b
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

    fmov    x6,  d4
    umov    x14, v4.d[1]
    fmov    x15, d20

    and     x5, x6,  x14
    and     x4, x15, x14
    bic     x3, x15, x14
    str     x4, [x26], #8

    bic     x7,  x4, x21
    bic     x8,  x7, x7, lsl #1
    and     x9,  x8, #0x5555555555555555
    add     x9,  x9, x7
    eor     x10, x9, x7
    and     x11, x9, x7
    and     x10, x10, #0xaaaaaaaaaaaaaaaa
    and     x12, x11, #0xaaaaaaaaaaaaaaaa
    orr     x10, x10, x12, lsl #1
    orr     x10, x10, x21
    lsr     x21, x11, #63
    orr     x13, x4, x21
    cmp     x13, #0
    csinc   x19, xzr, x19, ne

    bic     x3, x3, x10
    fmov    d0, x3
    pmull   v0.1q, v0.1d, v31.1d
    fmov    x7, d0
    eor     x7, x7, x22
    asr     x22, x7, #63

    orr     x8, x7, x3
    orr     x8, x8, x6
    mvn     x8, x8
    orr     x9, x23, x8, lsl #1
    bic     x9, x8, x9
    lsr     x23, x8, #63

    bic     x10, x5, x7
    orr     x10, x10, x3
    orr     x10, x10, x9

    ldr     x14, [sp, x16]
    str     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    mov     x10, x14
    lsr     x9,  x10, #1
    and     x9,  x9,  #0x5555555555555555
    sub     x11, x10, x9
    lsr     x9,  x11, #2
    and     x9,  x9,  #0x3333333333333333
    and     x11, x11, #0x3333333333333333
    add     x11, x11, x9
    add     x11, x11, x11, lsr #4
    and     x11, x11, #0x0f0f0f0f0f0f0f0f

    add     x9, x11, x25
    tst     x9, #0x0808080808080808
    b.ne    .Lbs_flatten_dense

    mul     x17, x11, x29

    and     x3,  x10, #0xff
    ubfx    x4,  x10, #8,  #8
    ubfx    x5,  x10, #16, #8
    ubfx    x6,  x10, #24, #8
    ubfx    x7,  x10, #32, #8
    ubfx    x8,  x10, #40, #8
    ubfx    x9,  x10, #48, #8
    lsr     x12, x10, #56

    ldr     q0, [x28, x3,  lsl #4]
    ldr     q1, [x27, x4,  lsl #4]
    ldr     q2, [x30, x5,  lsl #4]
    ldr     q3, [x20, x6,  lsl #4]
    ldr     q4, [x28, x7,  lsl #4]
    ldr     q5, [x27, x8,  lsl #4]
    ldr     q6, [x30, x9,  lsl #4]
    ldr     q7, [x20, x12, lsl #4]

    add     v0.4s, v0.4s, v14.4s
    add     v1.4s, v1.4s, v14.4s
    add     v2.4s, v2.4s, v14.4s
    add     v3.4s, v3.4s, v14.4s
    add     v4.4s, v4.4s, v15.4s
    add     v5.4s, v5.4s, v15.4s
    add     v6.4s, v6.4s, v15.4s
    add     v7.4s, v7.4s, v15.4s

    and     x3,  x17, #0xff
    ubfx    x4,  x17, #8,  #8
    ubfx    x5,  x17, #16, #8
    ubfx    x6,  x17, #24, #8
    ubfx    x7,  x17, #32, #8
    ubfx    x8,  x17, #40, #8
    ubfx    x9,  x17, #48, #8
    lsr     x12, x17, #56

    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x6, x2, x6, lsl #2
    add     x7, x2, x7, lsl #2
    add     x8, x2, x8, lsl #2
    add     x9, x2, x9, lsl #2

    str     q0, [x2]
    str     q1, [x3]
    str     q2, [x4]
    str     q3, [x5]
    str     q4, [x6]
    str     q5, [x7]
    str     q6, [x8]
    str     q7, [x9]

    add     x2, x2, x12, lsl #2

.Lbs_flatten_done:
    add     v14.4s, v14.4s, v11.4s
    add     v15.4s, v15.4s, v11.4s
    ldr     x13, [sp, #48]
    cmp     x19, x13
    b.ge    .Lbs_to_mode0
    cmp     x0, x1
    b.lo    .Lbs_loop

.Ltail_check_bs:
    ldr     x4, [sp, #288]
    cbz     x4, .Ldrain_ring
    movi    v0.16b, #0x20
    stp     q0, q0, [sp, #64]
    stp     q0, q0, [sp, #96]
    add     x3, sp, #64
.Ltail_copy_bs:
    ldrb    w5, [x0], #1
    strb    w5, [x3], #1
    subs    x4, x4, #1
    b.ne    .Ltail_copy_bs
    str     xzr, [sp, #288]
    mov     x1, #0
    ldp     q0, q1, [sp, #64]
    ldp     q2, q3, [sp, #96]
    b       .Lprocess_bs

.Lbs_to_mode0:
    movi    v29.16b, #0x3c          // M1 = op | quote
    movi    v30.4s,  #64            // Mode 0 stride
    movi    v11.16b, #0x0d
    mov     x19, #0
    str     x0, [sp, #56]
    cmp     x0, x1
    b.lo    .Lmain_loop
    b       .Ltail_check_nobs

.Lbs_flatten_dense:
    add     x17, x28, #16384
    mov     v16.16b, v14.16b
    movi    v17.4s, #8
    LUT_DENSE_M 0, 0
    LUT_DENSE_M 8, 8
    LUT_DENSE_M 16, 16
    LUT_DENSE_M 24, 24
    LUT_DENSE_M 32, 32
    LUT_DENSE_M 40, 40
    LUT_DENSE_M 48, 48
    LUT_DENSE_M 56, 56
    b       .Lbs_flatten_done

.Lbs_utf8_slow:
    mov     x19, #-1                    // not a clean block
    movi    v11.16b, #0x0d
    tbl     v16.16b, {v8.16b}, v0.16b
    tbl     v20.16b, {v9.16b}, v4.16b
    tbl     v17.16b, {v8.16b}, v1.16b
    tbl     v21.16b, {v9.16b}, v5.16b
    tbl     v18.16b, {v8.16b}, v2.16b
    tbl     v22.16b, {v9.16b}, v6.16b
    tbl     v19.16b, {v8.16b}, v3.16b
    tbl     v23.16b, {v9.16b}, v7.16b

    and     v16.16b, v16.16b, v20.16b
    and     v17.16b, v17.16b, v21.16b
    and     v18.16b, v18.16b, v22.16b
    and     v19.16b, v19.16b, v23.16b

    cmp     x24, #0
    mov     w9, #0x02
    csel    w9, w24, w9, ne
    ins     v20.b[15], w9

    ext     v20.16b, v20.16b, v16.16b, #15
    ext     v16.16b, v16.16b, v17.16b, #15
    ext     v17.16b, v17.16b, v18.16b, #15
    ext     v18.16b, v18.16b, v19.16b, #15
    umov    w13, v19.b[15]

    tbl     v19.16b, {v10.16b}, v0.16b
    tbl     v21.16b, {v10.16b}, v1.16b
    tbl     v22.16b, {v10.16b}, v2.16b
    tbl     v23.16b, {v10.16b}, v3.16b

    and     v20.16b, v20.16b, v19.16b
    and     v16.16b, v16.16b, v21.16b
    and     v17.16b, v17.16b, v22.16b
    and     v18.16b, v18.16b, v23.16b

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
    add     v20.16b, v20.16b, v19.16b
    add     v16.16b, v16.16b, v22.16b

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
    add     v17.16b, v17.16b, v19.16b
    add     v18.16b, v18.16b, v22.16b

    orr     v20.16b, v20.16b, v16.16b
    orr     v17.16b, v17.16b, v18.16b
    orr     v20.16b, v20.16b, v17.16b
    orr     v12.16b, v12.16b, v20.16b

    umov    w9,  v3.s[3]
    lsr     w10, w9, #24
    ubfx    w11, w9, #16, #8
    ubfx    w12, w9, #8,  #8
    cmp     w10, #12
    ccmp    w11, #14, #2, lo
    ccmp    w12, #15, #2, lo
    orr     x13, x13, #0x8000
    csel    x24, x13, xzr, hs
    mov     v13.16b, v3.16b
    movi    v11.4s,  #64
    b       .Lbs_after_nibbles

.Ldrain_ring_sync:
    umov    w13, v30.b[15]
    umov    w9,  v13.s[3]
    lsr     w10, w9, #24
    ubfx    w11, w9, #16, #8
    ubfx    w12, w9, #8,  #8
    cmp     w10, #12
    ccmp    w11, #14, #2, lo
    ccmp    w12, #15, #2, lo
    orr     x13, x13, #0x8000
    csel    x24, x13, xzr, hs
    dup     v14.4s, w26
    add     w12, w26, #32
    dup     v15.4s, w12

.Ldrain_ring:
    mov     x14, #4
.Ldrain_loop:
    ldr     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    fmov    d22, x10
    cnt     v22.8b, v22.8b
    fmov    x11, d22
    add     x17, x28, #16384
    mov     v16.16b, v14.16b
    movi    v17.4s, #8
    LUT_DENSE_M 0, 0
    LUT_DENSE_M 8, 8
    LUT_DENSE_M 16, 16
    LUT_DENSE_M 24, 24
    LUT_DENSE_M 32, 32
    LUT_DENSE_M 40, 40
    LUT_DENSE_M 48, 48
    LUT_DENSE_M 56, 56
    movi    v16.4s, #64
    add     v14.4s, v14.4s, v16.4s
    add     v15.4s, v15.4s, v16.4s
    subs    x14, x14, #1
    b.ne    .Ldrain_loop

.Lfinish:
    fmov    x9,  d12
    umov    x10, v12.d[1]
    orr     x9,  x9, x10
    orr     x9,  x9, x24
    cbnz    x9,  .Lret_utf8_err
    cbnz    x22, .Lret_unclosed
    ldr     x9,  [sp, #296]
    sub     x0,  x2, x9
    lsr     x0,  x0, #2
.Lepilogue:
    ldp     x19, x20, [sp, #128]
    ldp     x21, x22, [sp, #144]
    ldp     x23, x24, [sp, #160]
    ldp     x25, x26, [sp, #176]
    ldp     d8,  d9,  [sp, #192]
    ldp     d10, d11, [sp, #208]
    ldp     d12, d13, [sp, #224]
    ldp     d14, d15, [sp, #240]
    ldp     x27, x28, [sp, #256]
    ldp     x29, x30, [sp, #272]
    add     sp, sp, #304
    ret

.Lret_zero:
    mov     x0, #0
    b       .Lepilogue

.Lret_unclosed:
    mov     x0, #-1
    b       .Lepilogue

.Lret_utf8_err:
    mov     x0, #-2
    b       .Lepilogue
