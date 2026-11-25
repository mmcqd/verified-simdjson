// v14_unroll2: 2x Unrolled (128B/iter) 3-Mode Stage 1 Kernel with 4-slot LDP/STP Ring Buffer!
//
// Stack Frame (304 bytes):
//   [sp,   0 ..  31]: 4-slot ring buffer of uint64_t structural masks (ring[0..3])
//   [sp,  32 ..  95]: 64-byte space-padded tail buffer
//   [sp,  96 .. 103]: tail_rem (len & 63)
//   [sp, 104 .. 111]: end_ptr_64 (buf + (len & ~63))
//   [sp, 112 .. 255]: saved callee-saved regs (x19..x30, d8..d15)

    .text
    .p2align 6
    .globl _v14_unroll2
_v14_unroll2:
    sub     sp, sp, #304
    stp     x19, x20, [sp, #112]
    stp     x21, x22, [sp, #128]
    stp     x23, x24, [sp, #144]
    stp     x25, x26, [sp, #160]
    stp     d8,  d9,  [sp, #176]
    stp     d10, d11, [sp, #192]
    stp     d12, d13, [sp, #208]
    stp     d14, d15, [sp, #224]
    stp     x27, x28, [sp, #240]
    stp     x29, x30, [sp, #256]

    cbz     x1, .Lret_zero

    mov     x28, x3                 // lut_c0 (+0)
    add     x27, x28, #4096         // lut_c1 (+8)
    add     x30, x28, #8192         // lut_c2 (+16)
    add     x20, x28, #12288        // lut_c3 (+24)

    mov     x19, x2                 // out_base
    mov     x21, #0                 // prev_esc (bit 0)
    mov     x22, #0                 // prev_in_str (0 or -1)
    mov     x23, #0                 // prev_scalar (bit 0)
    mov     x24, #0                 // utf8_prev_inc (0 or 0x8000 | A3[15])
    orr     x25, xzr, #0x0303030303030303
    orr     x29, xzr, #0x0101010101010101

    // Init 4-slot ring [sp, #0..31] = 0, x16 = 0 (slot offset in {0, 8, 16, 24})
    stp     xzr, xzr, [sp]
    stp     xzr, xzr, [sp, #16]
    mov     x16, #0

    and     x13, x1, #63            // tail_rem
    str     x13, [sp, #96]
    bic     x4,  x1, #63            // full_bytes (multiple of 64)
    add     x5,  x0, x4             // end_ptr_64
    str     x5,  [sp, #104]
    bic     x4,  x1, #127           // full_bytes_128 (multiple of 128)
    add     x1,  x0, x4             // end_ptr_128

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
    movi    v12.16b, #0
    movi    v13.16b, #0

    mov     w9, #-256
    dup     v14.4s, w9
    mov     w9, #-224
    dup     v15.4s, w9
    mov     x26, #-256

    movz    x9, #0x0201
    movk    x9, #0x0804, lsl #16
    movk    x9, #0x2010, lsl #32
    movk    x9, #0x8040, lsl #48
    dup     v24.2d, x9

    movi    v25.16b, #0x0f
    movi    v28.16b, #0x1f          // M0: ws | op
    movi    v29.16b, #0x3c          // M1 (no-bs): op | quote
    movi    v30.4s,  #64            // Mode 0 stride = 64
    movi    d31, #0xffffffffffffffff

    // v26: low_tbl (bit 7 = 0x80 passthrough)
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

    // v27: high_tbl (bit 7 = 0x80 on lanes 8..15)
    movz    x9, #0x0001
    movk    x9, #0x0826, lsl #16
    movk    x9, #0x5000, lsl #32
    movk    x9, #0x1000, lsl #48
    fmov    d27, x9
    orr     x10, xzr, #0x8080808080808080
    ins     v27.d[1], x10

    cmp     x0, x1
    b.hs    .Lm0_rem64

// =========================================================================
// Helper macros
// =========================================================================
.macro SWAR_POPCNT mreg, outreg
    lsr     x9,  \mreg, #1
    and     x9,  x9,  #0x5555555555555555
    sub     \outreg, \mreg, x9
    lsr     x9,  \outreg, #2
    and     x9,  x9,  #0x3333333333333333
    and     \outreg, \outreg, #0x3333333333333333
    add     \outreg, \outreg, x9
    add     \outreg, \outreg, \outreg, lsr #4
    and     \outreg, \outreg, #0x0f0f0f0f0f0f0f0f
.endm

// Fast flatten of mask in `mreg` (preserves x13, x14, x15 if mreg != them; clobbers x3..x9, x12, x17, q0..q7)
.macro FLATTEN_FAST mreg, creg, stridev
    mul     x17, \creg, x29

    and     x3,  \mreg, #0xff
    ubfx    x4,  \mreg, #8,  #8
    ubfx    x5,  \mreg, #16, #8
    ubfx    x6,  \mreg, #24, #8
    ubfx    x7,  \mreg, #32, #8
    ubfx    x8,  \mreg, #40, #8
    ubfx    x9,  \mreg, #48, #8
    lsr     x12, \mreg, #56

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
    add     v14.4s, v14.4s, \stridev\().4s
    add     v15.4s, v15.4s, \stridev\().4s
.endm

.macro LUT_DENSE_UNIT mreg, creg, shift, cshift
    .if \shift == 0
        and     x3, \mreg, #0xff
    .else
        ubfx    x3, \mreg, #\shift, #8
    .endif
    add     x4, x17, x3, lsl #5
    ldp     q0, q1, [x4]
    add     v0.4s, v0.4s, v16.4s
    add     v1.4s, v1.4s, v16.4s
    stp     q0, q1, [x2]
    .if \cshift == 0
        and     x5, \creg, #0xff
    .else
        ubfx    x5, \creg, #\cshift, #8
    .endif
    add     x2, x2, x5, lsl #2
    .if \shift < 56
        add     v16.4s, v16.4s, v17.4s
    .endif
.endm

.macro FLATTEN_DENSE mreg, creg, stridev
    add     x17, x28, #16384
    mov     v16.16b, v14.16b
    movi    v17.4s, #8
    LUT_DENSE_UNIT \mreg, \creg, 0, 0
    LUT_DENSE_UNIT \mreg, \creg, 8, 8
    LUT_DENSE_UNIT \mreg, \creg, 16, 16
    LUT_DENSE_UNIT \mreg, \creg, 24, 24
    LUT_DENSE_UNIT \mreg, \creg, 32, 32
    LUT_DENSE_UNIT \mreg, \creg, 40, 40
    LUT_DENSE_UNIT \mreg, \creg, 48, 48
    LUT_DENSE_UNIT \mreg, \creg, 56, 56
    add     v14.4s, v14.4s, \stridev\().4s
    add     v15.4s, v15.4s, \stridev\().4s
.endm

// =========================================================================
// MODE 0: 2x UNROLLED (128B/iter) ASCII + NO-BACKSLASH LOOP
// =========================================================================
    .p2align 6
.Lm0_loop128:
    // --- Block A (bytes 0..63) ---
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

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

    orr     v22.16b, v0.16b, v1.16b
    orr     v23.16b, v2.16b, v3.16b
    orr     v23.16b, v22.16b, v23.16b   // v23 = or(clsA0..3)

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

    fmov    x6,  d4                     // M0_A
    umov    x14, v4.d[1]                // M1_A

    // --- Block B (bytes 64..127) ---
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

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

    // Shared 128B non-ASCII (bit 7) + backslash (bit 6) check!
    orr     v20.16b, v0.16b, v1.16b
    orr     v21.16b, v2.16b, v3.16b
    orr     v20.16b, v20.16b, v21.16b
    orr     v20.16b, v20.16b, v23.16b
    fmov    x15, d20
    umov    x13, v20.d[1]
    orr     x15, x15, x13
    orr     x15, x15, x24
    tst     x15, #0xc0c0c0c0c0c0c0c0
    b.ne    .Lm0_128_slow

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

    fmov    x13, d4                     // M0_B
    umov    x15, v4.d[1]                // M1_B

    // Scalar Stage 1A for Block A -> x10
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
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9                // new A -> x10

    // Scalar Stage 1A for Block B -> x12
    and     x5, x13, x15
    bic     x3, x15, x13
    fmov    d0, x3
    pmull   v0.1q, v0.1d, v31.1d
    fmov    x7, d0
    eor     x7, x7, x22
    asr     x22, x7, #63
    orr     x8, x7, x3
    orr     x8, x8, x13
    mvn     x8, x8
    orr     x9, x23, x8, lsl #1
    bic     x9, x8, x9
    lsr     x23, x8, #63
    bic     x12, x5, x7
    and     x11, x3, x7
    orr     x12, x12, x11
    orr     x12, x12, x9                // new B -> x12

    // 4-slot LDP/STP Ring Buffer (3 instructions for 128B!)
    add     x3, sp, x16
    ldp     x13, x15, [x3]              // pop old A -> x13, old B -> x15
    stp     x10, x12, [x3]              // push new A, new B
    eor     x16, x16, #16               // toggle slot 0 <-> 16!

    // SWAR popcount of BOTH old masks!
    SWAR_POPCNT x13, x11                // cA -> x11
    SWAR_POPCNT x15, x14                // cB -> x14

    // Combined fast/dense check for BOTH blocks!
    add     x8, x11, x25
    add     x9, x14, x25
    orr     x8, x8,  x9
    tst     x8, #0x0808080808080808
    b.ne    .Lm0_128_dense

    FLATTEN_FAST x13, x11, v30
    FLATTEN_FAST x15, x14, v30

.Lm0_128_done:
    cmp     x0, x1
    b.lo    .Lm0_loop128
    b       .Lm0_rem64

    .p2align 6
.Lm0_128_dense:
    // Fast-check Block A individually, then Block B individually
    add     x8, x11, x25
    tst     x8, #0x0808080808080808
    b.ne    .Lm0_128_dense_A
    FLATTEN_FAST x13, x11, v30
    b       .Lm0_128_do_B
.Lm0_128_dense_A:
    FLATTEN_DENSE x13, x11, v30
.Lm0_128_do_B:
    add     x9, x14, x25
    tst     x9, #0x0808080808080808
    b.ne    .Lm0_128_dense_B
    FLATTEN_FAST x15, x14, v30
    b       .Lm0_128_done
.Lm0_128_dense_B:
    FLATTEN_DENSE x15, x14, v30
    b       .Lm0_128_done

// Mode 0 slow transition from 128B loop: rewind x0 by 128 and dispatch!
.Lm0_128_slow:
    sub     x0, x0, #128
    tst     x15, #0x8080808080808080
    b.ne    .Lm0_enter_utf8
    // Backslash seen -> permanently switch to Mode 1 (2x unrolled 3-mask loop)!
    movi    v29.16b, #0x5c
    movi    v30.16b, #0x60
    movi    v11.4s,  #64
    b       .Lm1_loop128

.Lm0_enter_utf8:
    fmov    w26, s14
    sxtw    x26, w26
    cmp     x24, #0
    mov     w9, #0x02
    csel    w9, w24, w9, ne
    ins     v30.b[15], w9
    b       .Lm2_loop128

// Mode 0 remainder: at most one 64B block + tail (<= 63B)
.Lm0_rem64:
    ldr     x1, [sp, #104]              // end_ptr_64
    cmp     x0, x1
    b.hs    .Lm0_tail_check
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32
.Lm0_single:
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
    orr     v20.16b, v16.16b, v17.16b
    orr     v21.16b, v18.16b, v19.16b
    orr     v20.16b, v20.16b, v21.16b
    fmov    x15, d20
    umov    x14, v20.d[1]
    orr     x15, x15, x14
    orr     x15, x15, x24
    tst     x15, #0xc0c0c0c0c0c0c0c0
    b.ne    .Lm0_single_slow
    cmtst   v4.16b,  v16.16b, v28.16b
    cmtst   v5.16b,  v17.16b, v28.16b
    cmtst   v6.16b,  v18.16b, v28.16b
    cmtst   v7.16b,  v19.16b, v28.16b
    cmtst   v0.16b,  v16.16b, v29.16b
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
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9
    ldr     x13, [sp, x16]
    str     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    SWAR_POPCNT x13, x11
    FLATTEN_DENSE x13, x11, v30
.Lm0_tail_check:
    ldr     x4, [sp, #96]
    cbz     x4, .Ldrain_ring
    movi    v0.16b, #0x20
    stp     q0, q0, [sp, #32]
    stp     q0, q0, [sp, #64]
    add     x3, sp, #32
.Lm0_tail_copy:
    ldrb    w5, [x0], #1
    strb    w5, [x3], #1
    subs    x4, x4, #1
    b.ne    .Lm0_tail_copy
    str     xzr, [sp, #96]
    ldp     q0, q1, [sp, #32]
    ldp     q2, q3, [sp, #64]
    b       .Lm0_single

.Lm0_single_slow:
    // Switch to Mode 1 single-block (handles both UTF-8 and backslash!)
    movi    v29.16b, #0x5c
    movi    v30.16b, #0x60
    movi    v11.4s,  #64
    // v0..v3=hi, v4..v7=lo intact!
    b       .Lm1_single_after_nibbles

// =========================================================================
// MODE 1: 2x UNROLLED (128B/iter) 3-MASK LOOP (synthetic!)
//   - Paired M2 addp across Block A & Block B (-0.5 NEON op/64B!)
//   - Shared 128B ASCII check (-0.5 NEON op/64B!)
//   - v11.4s = #64 (-1 NEON op/64B!), SWAR popcount (-2 NEON ops/64B!)
//   - LDP/STP + EOR #16 ring buffer!
// =========================================================================
    .p2align 6
.Lm1_loop128:
    // --- Block A (bytes 0..63) ---
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

    // Accumulate Block A hi OR into v23 for shared 128B ASCII check
    orr     v22.16b, v0.16b, v1.16b
    orr     v23.16b, v2.16b, v3.16b
    orr     v23.16b, v22.16b, v23.16b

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

    cmtst   v4.16b,  v0.16b, v28.16b    // M0_A
    cmtst   v5.16b,  v1.16b, v28.16b
    cmtst   v6.16b,  v2.16b, v28.16b
    cmtst   v7.16b,  v3.16b, v28.16b

    cmtst   v16.16b, v0.16b, v29.16b    // M1_A
    cmtst   v17.16b, v1.16b, v29.16b
    cmtst   v18.16b, v2.16b, v29.16b
    cmtst   v19.16b, v3.16b, v29.16b

    cmtst   v20.16b, v0.16b, v30.16b    // M2_A
    cmtst   v21.16b, v1.16b, v30.16b
    cmtst   v22.16b, v2.16b, v30.16b
    cmtst   v3.16b,  v3.16b, v30.16b    // keep v23 intact!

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
    and     v3.16b,  v3.16b,  v24.16b

    addp    v4.16b,  v4.16b,  v5.16b
    addp    v6.16b,  v6.16b,  v7.16b
    addp    v16.16b, v16.16b, v17.16b
    addp    v18.16b, v18.16b, v19.16b
    addp    v20.16b, v20.16b, v21.16b
    addp    v22.16b, v22.16b, v3.16b

    addp    v4.16b,  v4.16b,  v6.16b
    addp    v16.16b, v16.16b, v18.16b
    addp    v20.16b, v20.16b, v22.16b   // v20 = M2_A (16B ready to pair with M2_B!)

    addp    v4.16b,  v4.16b,  v16.16b

    fmov    x6,  d4                     // M0_A
    umov    x14, v4.d[1]                // M1_A
    // Keep v20 (M2_A) and v23 (hi_or_A) live across Block B!

    // --- Block B (bytes 64..127) ---
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

    // Shared 128B ASCII check!
    orr     v21.16b, v0.16b, v1.16b
    orr     v22.16b, v2.16b, v3.16b
    orr     v21.16b, v21.16b, v22.16b
    orr     v21.16b, v21.16b, v23.16b
    fmov    x15, d21
    umov    x13, v21.d[1]
    orr     x15, x15, x13
    orr     x15, x15, x24
    tst     x15, #0x8888888888888888
    b.ne    .Lm1_128_utf8_slow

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

    cmtst   v4.16b,  v0.16b, v28.16b    // M0_B
    cmtst   v5.16b,  v1.16b, v28.16b
    cmtst   v6.16b,  v2.16b, v28.16b
    cmtst   v7.16b,  v3.16b, v28.16b

    cmtst   v16.16b, v0.16b, v29.16b    // M1_B
    cmtst   v17.16b, v1.16b, v29.16b
    cmtst   v18.16b, v2.16b, v29.16b
    cmtst   v19.16b, v3.16b, v29.16b

    cmtst   v21.16b, v0.16b, v30.16b    // M2_B (v20 holds M2_A!)
    cmtst   v22.16b, v1.16b, v30.16b
    cmtst   v23.16b, v2.16b, v30.16b
    cmtst   v3.16b,  v3.16b, v30.16b

    and     v4.16b,  v4.16b,  v24.16b
    and     v5.16b,  v5.16b,  v24.16b
    and     v6.16b,  v6.16b,  v24.16b
    and     v7.16b,  v7.16b,  v24.16b
    and     v16.16b, v16.16b, v24.16b
    and     v17.16b, v17.16b, v24.16b
    and     v18.16b, v18.16b, v24.16b
    and     v19.16b, v19.16b, v24.16b
    and     v21.16b, v21.16b, v24.16b
    and     v22.16b, v22.16b, v24.16b
    and     v23.16b, v23.16b, v24.16b
    and     v3.16b,  v3.16b,  v24.16b

    addp    v4.16b,  v4.16b,  v5.16b
    addp    v6.16b,  v6.16b,  v7.16b
    addp    v16.16b, v16.16b, v17.16b
    addp    v18.16b, v18.16b, v19.16b
    addp    v21.16b, v21.16b, v22.16b
    addp    v23.16b, v23.16b, v3.16b

    addp    v4.16b,  v4.16b,  v6.16b
    addp    v16.16b, v16.16b, v18.16b
    addp    v21.16b, v21.16b, v23.16b

    addp    v4.16b,  v4.16b,  v16.16b
    addp    v20.16b, v20.16b, v21.16b   // PAIRED M2_A | M2_B! Saves 1 addp!

    fmov    x15, d20                    // M2_A
    umov    x17, v20.d[1]               // M2_B
    fmov    x13, d4                     // M0_B
    umov    x26, v4.d[1]                // M1_B (x26 free in Mode 1!)

    // Scalar Stage 1A for Block A (M0=x6, M1=x14, M2=x15) -> save to x14!
    and     x5, x6,  x14                // op_A
    and     x4, x15, x14                // bs_A
    bic     x3, x15, x14                // raw_quotes_A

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

    bic     x14, x5, x7
    and     x11, x3, x7
    orr     x14, x14, x11
    orr     x14, x14, x9                // new A -> x14!

    // Scalar Stage 1A for Block B (M0=x13, M1=x26, M2=x17) -> x10!
    and     x5, x13, x26                // op_B
    and     x4, x17, x26                // bs_B
    bic     x3, x17, x26                // raw_quotes_B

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

    bic     x3, x3, x10
    fmov    d0, x3
    pmull   v0.1q, v0.1d, v31.1d
    fmov    x7, d0
    eor     x7, x7, x22
    asr     x22, x7, #63

    orr     x8, x7, x3
    orr     x8, x8, x13
    mvn     x8, x8
    orr     x9, x23, x8, lsl #1
    bic     x9, x8, x9
    lsr     x23, x8, #63

    bic     x10, x5, x7
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9                // new B -> x10!

    // 4-slot LDP/STP Ring Buffer!
    add     x3, sp, x16
    ldp     x13, x15, [x3]              // old A -> x13, old B -> x15
    stp     x14, x10, [x3]              // push new A, new B
    eor     x16, x16, #16

    SWAR_POPCNT x13, x11                // cA -> x11
    SWAR_POPCNT x15, x14                // cB -> x14

    add     x8, x11, x25
    add     x9, x14, x25
    orr     x8, x8,  x9
    tst     x8, #0x0808080808080808
    b.ne    .Lm1_128_dense

    FLATTEN_FAST x13, x11, v11
    FLATTEN_FAST x15, x14, v11

.Lm1_128_done:
    cmp     x0, x1
    b.lo    .Lm1_loop128
    b       .Lm1_rem64

    .p2align 6
.Lm1_128_dense:
    add     x8, x11, x25
    tst     x8, #0x0808080808080808
    b.ne    .Lm1_128_dense_A
    FLATTEN_FAST x13, x11, v11
    b       .Lm1_128_do_B
.Lm1_128_dense_A:
    FLATTEN_DENSE x13, x11, v11
.Lm1_128_do_B:
    add     x9, x14, x25
    tst     x9, #0x0808080808080808
    b.ne    .Lm1_128_dense_B
    FLATTEN_FAST x15, x14, v11
    b       .Lm1_128_done
.Lm1_128_dense_B:
    FLATTEN_DENSE x15, x14, v11
    b       .Lm1_128_done

// Mode 1 cold UTF-8 inside 128B loop: rewind 128B and process 2 single blocks via .Lm1_single!
.Lm1_128_utf8_slow:
    sub     x0, x0, #128
    mov     x26, #2
.Lm1_utf8_2blk:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b
    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4
    // Run full UTF-8 + 3-mask + dense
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
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9
    ldr     x13, [sp, x16]
    str     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    SWAR_POPCNT x13, x11
    FLATTEN_DENSE x13, x11, v11
    subs    x26, x26, #1
    b.ne    .Lm1_utf8_2blk
    b       .Lm1_128_done

// Mode 1 remainder (64B + tail)
.Lm1_rem64:
    ldr     x1, [sp, #104]
    cmp     x0, x1
    b.hs    .Lm1_tail_check
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32
.Lm1_single:
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b
    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4
.Lm1_single_after_nibbles:
    // Always run UTF-8 check on remainder/tail block (at most 2 blocks total!)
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
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9
    ldr     x13, [sp, x16]
    str     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    SWAR_POPCNT x13, x11
    FLATTEN_DENSE x13, x11, v11
.Lm1_tail_check:
    ldr     x4, [sp, #96]
    cbz     x4, .Ldrain_ring
    movi    v0.16b, #0x20
    stp     q0, q0, [sp, #32]
    stp     q0, q0, [sp, #64]
    add     x3, sp, #32
.Lm1_tail_copy:
    ldrb    w5, [x0], #1
    strb    w5, [x3], #1
    subs    x4, x4, #1
    b.ne    .Lm1_tail_copy
    str     xzr, [sp, #96]
    ldp     q0, q1, [sp, #32]
    ldp     q2, q3, [sp, #64]
    b       .Lm1_single

// =========================================================================
// MODE 2: 2x UNROLLED (128B/iter) UTF-8 + NO-BACKSLASH LOOP!
//   - Lean Keiser-Lemire UTF-8 (v30 = prev_A, deferred incomplete check)
//   - Shared 128B bs check (-0.5 NEON op/64B!)
//   - Zero-NEON Bidir8 CTZ + LDP/STP ring!
// =========================================================================
.macro UTF8_64_STEP
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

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

    // Stage 1A cls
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
.endm

.macro BIDIR8_FLATTEN mreg, totreg
    mov     x3, #4
    cmp     \totreg, #4
    csel    x3, \totreg, x3, hi
    add     x4, x2, x3, lsl #2
    rbit    x5, \mreg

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

    rbit    x7, \mreg
    sub     x6, \mreg, #1
    clz     x7, x7
    and     \mreg, \mreg, x6
    add     w8, w26, w7
    rbit    x7, \mreg
    sub     x6, \mreg, #1
    clz     x7, x7
    and     \mreg, \mreg, x6
    add     w9, w26, w7
    stp     w8, w9, [x2]

    rbit    x7, \mreg
    sub     x6, \mreg, #1
    clz     x7, x7
    and     \mreg, \mreg, x6
    add     w8, w26, w7
    rbit    x7, \mreg
    clz     x7, x7
    add     w9, w26, w7
    stp     w8, w9, [x2, #8]

    add     x2, x2, \totreg, lsl #2
    add     x26, x26, #64
.endm

    .p2align 6
.Lm2_loop128:
    // Save old v13/v30? No, if bs triggers (almost never in Mode 2), we only need to finish Block A & B!
    // Actually: check bs on Block A and Block B combined! Wait: if Block B has bs, we ALREADY updated v12/v13/v30 for Block A & B!
    // So in Mode 2, check bs AFTER computing cls for Block A (save cls_or_A in v14! Wait: v14/v15 are UNUSED in Mode 2!!)!
    // YES! v14 and v15 are 100% FREE in Mode 2 (we use scalar x26!)!!
    // Save v12/v13/v30? No: if bs triggers on 128B, we ALREADY validated UTF-8 on BOTH blocks A & B cleanly!
    // We ONLY need to re-run Stage 1A (3-mask) on the 2 blocks without re-running UTF-8!!
    // So on .Lm2_128_to_bs, we just rewind x0 by 128 and run 3-mask Stage 1A (SKIPPING UTF-8!) on 2 blocks, then enter .Lm1_loop128!!

    // --- Block A ---
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32
    UTF8_64_STEP

    orr     v14.16b, v0.16b, v1.16b
    orr     v15.16b, v2.16b, v3.16b
    orr     v14.16b, v14.16b, v15.16b   // v14 = or(clsA0..3)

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
    fmov    x6,  d4                     // M0_A
    umov    x14, v4.d[1]                // M1_A

    // --- Block B ---
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32
    UTF8_64_STEP

    // Shared 128B backslash check (9 NEON ops / 2 blocks = 4.5/64B!)
    orr     v20.16b, v0.16b, v1.16b
    orr     v21.16b, v2.16b, v3.16b
    orr     v20.16b, v20.16b, v21.16b
    orr     v20.16b, v20.16b, v14.16b
    fmov    x15, d20
    umov    x13, v20.d[1]
    orr     x15, x15, x13
    tst     x15, #0x4040404040404040
    b.ne    .Lm2_128_to_bs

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
    fmov    x13, d4                     // M0_B
    umov    x15, v4.d[1]                // M1_B

    // Scalar Stage 1A for Block A -> x10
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
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9

    // Scalar Stage 1A for Block B -> x12
    and     x5, x13, x15
    bic     x3, x15, x13
    fmov    d0, x3
    pmull   v0.1q, v0.1d, v31.1d
    fmov    x7, d0
    eor     x7, x7, x22
    asr     x22, x7, #63
    orr     x8, x7, x3
    orr     x8, x8, x13
    mvn     x8, x8
    orr     x9, x23, x8, lsl #1
    bic     x9, x8, x9
    lsr     x23, x8, #63
    bic     x12, x5, x7
    and     x11, x3, x7
    orr     x12, x12, x11
    orr     x12, x12, x9

    // 4-slot LDP/STP Ring Buffer!
    add     x3, sp, x16
    ldp     x13, x15, [x3]              // old A -> x13, old B -> x15
    stp     x10, x12, [x3]
    eor     x16, x16, #16

    // SWAR popcount + total popcount for BOTH old masks!
    SWAR_POPCNT x13, x11
    mul     x17, x11, x29
    lsr     x10, x17, #56               // totA -> x10
    SWAR_POPCNT x15, x14
    mul     x17, x14, x29
    lsr     x12, x17, #56               // totB -> x12

    // Combined tot <= 8 check for BOTH blocks!
    cmp     x10, #8
    ccmp    x12, #8, #0, ls
    b.hi    .Lm2_128_gt8

    BIDIR8_FLATTEN x13, x10
    BIDIR8_FLATTEN x15, x12

.Lm2_128_done:
    cmp     x0, x1
    b.lo    .Lm2_loop128
    b       .Lm2_rem64

.Lm2_128_gt8:
    dup     v14.4s, w26
    add     w9, w26, #32
    dup     v15.4s, w9
    movi    v18.4s, #64
    FLATTEN_DENSE x13, x11, v18
    FLATTEN_DENSE x15, x14, v18
    add     x26, x26, #128
    b       .Lm2_128_done

.Lm2_128_to_bs:
    // UTF-8 already validated on both blocks! Compute x24, sync v14/v15, switch to Mode 1,
    // and run 3-mask Stage 1A (skipping UTF-8!) on the 2 rewound blocks!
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
    add     w9, w26, #32
    dup     v15.4s, w9
    movi    v29.16b, #0x5c
    movi    v30.16b, #0x60
    movi    v11.4s,  #64
    sub     x0, x0, #128
    mov     x26, #2
.Lm2_bs_2blk:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b
    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4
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
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9
    ldr     x13, [sp, x16]
    str     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    SWAR_POPCNT x13, x11
    FLATTEN_DENSE x13, x11, v11
    subs    x26, x26, #1
    b.ne    .Lm2_bs_2blk
    b       .Lm1_128_done

// Mode 2 remainder: sync x24 + v14/v15 and hand off to Mode 1 remainder (handles both UTF-8 and bs cleanly!)
.Lm2_rem64:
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
    add     w9, w26, #32
    dup     v15.4s, w9
    movi    v29.16b, #0x5c
    movi    v30.16b, #0x60
    movi    v11.4s,  #64
    b       .Lm1_rem64

// =========================================================================
// RING DRAIN (4 remaining blocks)
// =========================================================================
.Ldrain_ring:
    movi    v18.4s, #64
    mov     x14, #4
.Ldrain_loop:
    ldr     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    SWAR_POPCNT x10, x11
    FLATTEN_DENSE x10, x11, v18
    subs    x14, x14, #1
    b.ne    .Ldrain_loop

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
    ldp     x19, x20, [sp, #112]
    ldp     x21, x22, [sp, #128]
    ldp     x23, x24, [sp, #144]
    ldp     x25, x26, [sp, #160]
    ldp     d8,  d9,  [sp, #176]
    ldp     d10, d11, [sp, #192]
    ldp     d12, d13, [sp, #208]
    ldp     d14, d15, [sp, #224]
    ldp     x27, x28, [sp, #240]
    ldp     x29, x30, [sp, #256]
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
