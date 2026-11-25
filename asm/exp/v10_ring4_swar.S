// v10_ring4_swar: 4-deep Ring Buffer + 47-NEON-op 2-mask Stage 1A + Scalar SWAR ASCII/Backslash/Popcount!
//
// Stack Frame (272 bytes):
//   [sp,   0 ..  31]: 4-slot ring buffer of 64-bit structural masks (initialized to 0)
//   [sp,  32 ..  95]: 64-byte space-padded tail buffer
//   [sp,  96 .. 103]: tail_rem (len & 63)
//   [sp, 112 .. 255]: saved callee-saved regs (x19..x30, d8..d15)
//
// Invariant across ALL 3 modes:
//   - ring[0..3] holds the 4 most recently computed 64-bit structural masks
//   - x16 in {0, 8, 16, 24} is the current ring slot (oldest mask to pop, overwritten by newest)
//   - v14.4s = {base, base, base, base}, v15.4s = {base+32, ...}, where base starts at -256
//     (4 blocks behind the input cursor!)
//   - In Mode 2 (UTF-8), x26 holds scalar `base` (synced to/from v14 on mode entry/exit)
//   - In Mode 1 (bs), x26 holds MAGIC = 0x0002040810204081 for SWAR backslash movemask
//   - x25 holds C5C = 0x5c5c5c5c5c5c5c5c (constant across all modes)
//   - v30.4s = {64, 64, 64, 64} (constant across all modes — kills `movi v16.4s, #64`!)

    .text
    .p2align 4
    .globl _v10_ring4_swar
_v10_ring4_swar:
    sub     sp, sp, #272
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

    // Fast exit for len == 0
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
    orr     x29, xzr, #0x0101010101010101

    // x25 = 0x5c5c5c5c5c5c5c5c (C5C)
    movz    x25, #0x5c5c
    movk    x25, #0x5c5c, lsl #16
    movk    x25, #0x5c5c, lsl #32
    movk    x25, #0x5c5c, lsl #48

    // Initialize 4-slot ring buffer to 0, ring cursor x16 = 0
    stp     xzr, xzr, [sp]
    stp     xzr, xzr, [sp, #16]
    mov     x16, #0

    and     x13, x1, #63            // tail_rem = len & 63
    str     x13, [sp, #96]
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

    // Base vectors start at -256 / -224 (4 blocks behind input cursor!)
    mov     w9, #-256
    dup     v14.4s, w9
    mov     w9, #-224
    dup     v15.4s, w9
    mov     x26, #-256              // scalar base (tracks v14 in Mode 0/2)

    movz    x9, #0x0201
    movk    x9, #0x0804, lsl #16
    movk    x9, #0x2010, lsl #32
    movk    x9, #0x8040, lsl #48
    dup     v24.2d, x9

    movi    v25.16b, #0x0f
    movi    v28.16b, #0x1f          // M0: ws | op
    movi    v29.16b, #0x3c          // M1: op | quote (USED IN ALL 3 MODES!)
    movi    v30.4s,  #64            // block stride = 64 (constant!)
    movi    d31, #0xffffffffffffffff

    // v26: low_tbl (standard 7-bit)
    movz    x9, #0x0002
    movk    x9, #0x0020, lsl #16
    fmov    d26, x9
    movz    x10, #0x0100
    movk    x10, #0x1009, lsl #16
    movk    x10, #0x1144, lsl #32
    ins     v26.d[1], x10

    // v27: high_tbl (standard 7-bit)
    movz    x9, #0x0001
    movk    x9, #0x0826, lsl #16
    movk    x9, #0x5000, lsl #32
    movk    x9, #0x1000, lsl #48
    fmov    d27, x9

    cmp     x0, x1
    b.hs    .Ltail_check_m0

// =========================================================================
// MODE 0: ASCII + NO-BACKSLASH LOOP
//   Stage 1A: 47 NEON ops! (Scalar SWAR checks non-ASCII + backslash!)
//   Stage 1B: 4-deep ring buffer + SWAR popcount + 10 NEON ops!
//   TOTAL = 57 NEON ops/block (14.25 cycles = 19.9 GB/s theoretical!)
// =========================================================================
    .p2align 4
.Lm0_loop:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

.Lm0_process:
    // --- SCALAR SWAR ASCII + BACKSLASH CHECK (0 NEON ops!) ---
    ldp     x3,  x4,  [x0, #-64]
    ldp     x5,  x6,  [x0, #-48]
    ldp     x7,  x8,  [x0, #-32]
    ldp     x9,  x10, [x0, #-16]

    // Non-ASCII check (bit 7 of any byte, or prev_inc x24)
    orr     x11, x3,  x4
    orr     x12, x5,  x6
    orr     x13, x7,  x8
    orr     x14, x9,  x10
    orr     x11, x11, x12
    orr     x13, x13, x14
    orr     x11, x11, x13
    orr     x11, x11, x24
    tst     x11, #0x8080808080808080
    b.ne    .Lm0_to_utf8

    // Exact ASCII backslash check: t = w ^ C5C; z = C80 & ~(t + C7F)
    orr     x14, xzr, #0x7f7f7f7f7f7f7f7f
    eor     x3,  x3,  x25
    eor     x4,  x4,  x25
    eor     x5,  x5,  x25
    eor     x6,  x6,  x25
    eor     x7,  x7,  x25
    eor     x8,  x8,  x25
    eor     x9,  x9,  x25
    eor     x10, x10, x25

    add     x3,  x3,  x14
    add     x4,  x4,  x14
    add     x5,  x5,  x14
    add     x6,  x6,  x14
    add     x7,  x7,  x14
    add     x8,  x8,  x14
    add     x9,  x9,  x14
    add     x10, x10, x14

    and     x3,  x3,  x4            // bit 7 is 0 iff EITHER word had a 0x5c byte!
    and     x5,  x5,  x6
    and     x7,  x7,  x8
    and     x9,  x9,  x10
    and     x3,  x3,  x5
    and     x7,  x7,  x9
    and     x3,  x3,  x7
    mvn     x3,  x3                 // bit 7 is 1 iff ANY of the 64 bytes was 0x5c!
    tst     x3,  #0x8080808080808080
    b.ne    .Lm0_to_bs

    // --- NEON STAGE 1A (47 NEON ops!) ---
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

    cmtst   v4.16b,  v0.16b, v28.16b    // M0 = ws | op
    cmtst   v5.16b,  v1.16b, v28.16b
    cmtst   v6.16b,  v2.16b, v28.16b
    cmtst   v7.16b,  v3.16b, v28.16b

    cmtst   v16.16b, v0.16b, v29.16b    // M1 = op | quote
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
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9                // x10 = new structurals

    // --- 4-DEEP RING BUFFER POP/PUSH ---
    ldr     x13, [sp, x16]              // pop mask from 4 iterations ago!
    str     x10, [sp, x16]              // push new mask
    add     x16, x16, #8
    and     x16, x16, #24
    mov     x10, x13

    // --- STAGE 1B (SWAR popcount + 10 NEON ops!) ---
    lsr     x9,  x10, #1
    and     x9,  x9,  #0x5555555555555555
    sub     x11, x10, x9
    lsr     x9,  x11, #2
    and     x9,  x9,  #0x3333333333333333
    and     x11, x11, #0x3333333333333333
    add     x11, x11, x9
    add     x11, x11, x11, lsr #4
    and     x11, x11, #0x0f0f0f0f0f0f0f0f

    orr     x14, xzr, #0x0303030303030303
    add     x9,  x11, x14
    tst     x9,  #0x0808080808080808
    b.ne    .Lm0_flatten_dense

.Lm0_flatten_fast:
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

.Lm0_done:
    add     v14.4s, v14.4s, v30.4s
    add     v15.4s, v15.4s, v30.4s
    cmp     x0, x1
    b.lo    .Lm0_loop

.Ltail_check_m0:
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
    mov     x1, #0
    add     x0, sp, #96             // so [x0, #-64..-16] points at tail_buf [sp, #32..95]!
    ldp     q0, q1, [sp, #32]
    ldp     q2, q3, [sp, #64]
    b       .Lm0_process

    .p2align 4
.Lm0_flatten_dense:
    // SWAR-prefix + parallel-base dense flatten (zero serial x2/v16 chains!)
    mul     x17, x11, x29
    add     x15, x28, #16384

    and     x3,  x17, #0xff
    ubfx    x4,  x17, #8,  #8
    ubfx    x5,  x17, #16, #8
    ubfx    x6,  x17, #24, #8
    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x6, x2, x6, lsl #2

    movi    v17.4s, #8
    movi    v18.4s, #16
    movi    v19.4s, #24
    add     v20.4s, v14.4s, v17.4s
    add     v21.4s, v14.4s, v18.4s
    add     v22.4s, v14.4s, v19.4s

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
    add     v2.4s, v2.4s, v20.4s
    add     v3.4s, v3.4s, v20.4s
    add     v4.4s, v4.4s, v21.4s
    add     v5.4s, v5.4s, v21.4s
    add     v6.4s, v6.4s, v22.4s
    add     v7.4s, v7.4s, v22.4s

    stp     q0, q1, [x2]
    stp     q2, q3, [x3]
    stp     q4, q5, [x4]
    stp     q6, q7, [x5]

    ubfx    x3,  x17, #32, #8
    ubfx    x4,  x17, #40, #8
    ubfx    x5,  x17, #48, #8
    lsr     x14, x17, #56
    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x2, x2, x14, lsl #2

    add     v20.4s, v15.4s, v17.4s
    add     v21.4s, v15.4s, v18.4s
    add     v22.4s, v15.4s, v19.4s

    ubfx    x7,  x10, #32, #8
    ubfx    x8,  x10, #40, #8
    ubfx    x9,  x10, #48, #8
    lsr     x12, x10, #56
    add     x7,  x15, x7,  lsl #5
    add     x8,  x15, x8,  lsl #5
    add     x9,  x15, x9,  lsl #5
    add     x12, x15, x12, lsl #5

    ldp     q0, q1, [x7]
    ldp     q2, q3, [x8]
    ldp     q4, q5, [x9]
    ldp     q6, q7, [x12]

    add     v0.4s, v0.4s, v15.4s
    add     v1.4s, v1.4s, v15.4s
    add     v2.4s, v2.4s, v20.4s
    add     v3.4s, v3.4s, v20.4s
    add     v4.4s, v4.4s, v21.4s
    add     v5.4s, v5.4s, v21.4s
    add     v6.4s, v6.4s, v22.4s
    add     v7.4s, v7.4s, v22.4s

    stp     q0, q1, [x6]
    stp     q2, q3, [x3]
    stp     q4, q5, [x4]
    stp     q6, q7, [x5]
    b       .Lm0_done

// Transitions from Mode 0:
.Lm0_to_bs:
    // Load MAGIC = 0x0002040810204081 into x26 and enter Mode 1!
    movz    x26, #0x4081
    movk    x26, #0x1020, lsl #16
    movk    x26, #0x0408, lsl #32
    movk    x26, #0x0002, lsl #48
    b       .Lm1_process

.Lm0_to_utf8:
    // Sync scalar base x26 from v14.s[0] and enter Mode 2!
    fmov    w26, s14
    sxtw    x26, w26
    b       .Lm2_process

// =========================================================================
// MODE 1: BACKSLASH + ASCII LOOP (synthetic!)
//   Stage 1A: 47 NEON ops (EXACT SAME 2-mask NEON!) + Scalar SWAR 64-bit `bs`!
//   Stage 1B: 4-deep ring buffer + SWAR popcount + 10 NEON ops!
//   TOTAL = 57 NEON ops/block (down from 78 = -27% NEON OPS ON SYNTHETIC!!)
// =========================================================================
    .p2align 4
.Lm1_loop:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

.Lm1_process:
    // --- NEON STAGE 1A (47 NEON ops, 2 masks: M0=ws|op, M1=op|quote!) ---
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

    // Scalar non-ASCII check + exact SWAR 64-bit backslash bitmask! (0 NEON ops!)
    ldp     x3,  x4,  [x0, #-64]
    ldp     x5,  x6,  [x0, #-48]
    ldp     x7,  x8,  [x0, #-32]
    ldp     x9,  x10, [x0, #-16]

    orr     x11, x3,  x4
    orr     x12, x5,  x6
    orr     x13, x7,  x8
    orr     x14, x9,  x10
    orr     x11, x11, x12
    orr     x13, x13, x14
    orr     x11, x11, x13
    orr     x11, x11, x24
    tst     x11, #0x8080808080808080
    b.ne    .Lm1_utf8_slow

    // Exact ASCII SWAR backslash movemask -> x4!
    orr     x14, xzr, #0x7f7f7f7f7f7f7f7f
    orr     x15, xzr, #0x8080808080808080

    eor     x3,  x3,  x25
    add     x3,  x3,  x14
    bic     x3,  x15, x3
    mul     x3,  x3,  x26
    lsr     x11, x3,  #56               // bs byte 0

    eor     x4,  x4,  x25
    add     x4,  x4,  x14
    bic     x4,  x15, x4
    mul     x4,  x4,  x26
    lsr     x4,  x4,  #56
    orr     x11, x11, x4, lsl #8        // bs byte 1

    eor     x5,  x5,  x25
    add     x5,  x5,  x14
    bic     x5,  x15, x5
    mul     x5,  x5,  x26
    lsr     x5,  x5,  #56
    orr     x11, x11, x5, lsl #16       // bs byte 2

    eor     x6,  x6,  x25
    add     x6,  x6,  x14
    bic     x6,  x15, x6
    mul     x6,  x6,  x26
    lsr     x6,  x6,  #56
    orr     x11, x11, x6, lsl #24       // bs byte 3

    eor     x7,  x7,  x25
    add     x7,  x7,  x14
    bic     x7,  x15, x7
    mul     x7,  x7,  x26
    lsr     x7,  x7,  #56
    orr     x11, x11, x7, lsl #32       // bs byte 4

    eor     x8,  x8,  x25
    add     x8,  x8,  x14
    bic     x8,  x15, x8
    mul     x8,  x8,  x26
    lsr     x8,  x8,  #56
    orr     x11, x11, x8, lsl #40       // bs byte 5

    eor     x9,  x9,  x25
    add     x9,  x9,  x14
    bic     x9,  x15, x9
    mul     x9,  x9,  x26
    lsr     x9,  x9,  #56
    orr     x11, x11, x9, lsl #48       // bs byte 6

    eor     x10, x10, x25
    add     x10, x10, x14
    bic     x10, x15, x10
    mul     x10, x10, x26
    and     x10, x10, #0xff00000000000000
    orr     x4,  x11, x10               // x4 = exact 64-bit backslash mask!

.Lm1_after_bs:
    // Continue NEON Stage 1A (v0..v3=hi, v4..v7=lo intact!)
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

    cmtst   v16.16b, v0.16b, v29.16b    // M1 = op | quote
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

    fmov    x6,  d4                     // M0 = sep
    umov    x14, v4.d[1]                // M1 = op | raw_quotes

    and     x5, x6,  x14                // op
    bic     x3, x14, x6                 // raw_quotes

    // Branchless 10-op escape carry-chain on x4 (bs)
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

    bic     x3, x3, x10                 // real_quotes = raw_quotes & ~escaped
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

    // 4-deep ring pop/push
    ldr     x13, [sp, x16]
    str     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    mov     x10, x13

    // Stage 1B (SWAR popcount + 10 NEON ops!)
    lsr     x9,  x10, #1
    and     x9,  x9,  #0x5555555555555555
    sub     x11, x10, x9
    lsr     x9,  x11, #2
    and     x9,  x9,  #0x3333333333333333
    and     x11, x11, #0x3333333333333333
    add     x11, x11, x9
    add     x11, x11, x11, lsr #4
    and     x11, x11, #0x0f0f0f0f0f0f0f0f

    orr     x14, xzr, #0x0303030303030303
    add     x9,  x11, x14
    tst     x9,  #0x0808080808080808
    b.ne    .Lm1_flatten_dense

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

.Lm1_done:
    add     v14.4s, v14.4s, v30.4s
    add     v15.4s, v15.4s, v30.4s
    cmp     x0, x1
    b.lo    .Lm1_loop

.Ltail_check_m1:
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
    mov     x1, #0
    add     x0, sp, #96
    ldp     q0, q1, [sp, #32]
    ldp     q2, q3, [sp, #64]
    b       .Lm1_process

.Lm1_flatten_dense:
    mul     x17, x11, x29
    add     x15, x28, #16384
    and     x3,  x17, #0xff
    ubfx    x4,  x17, #8,  #8
    ubfx    x5,  x17, #16, #8
    ubfx    x6,  x17, #24, #8
    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x6, x2, x6, lsl #2
    movi    v17.4s, #8
    movi    v18.4s, #16
    movi    v19.4s, #24
    add     v20.4s, v14.4s, v17.4s
    add     v21.4s, v14.4s, v18.4s
    add     v22.4s, v14.4s, v19.4s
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
    add     v2.4s, v2.4s, v20.4s
    add     v3.4s, v3.4s, v20.4s
    add     v4.4s, v4.4s, v21.4s
    add     v5.4s, v5.4s, v21.4s
    add     v6.4s, v6.4s, v22.4s
    add     v7.4s, v7.4s, v22.4s
    stp     q0, q1, [x2]
    stp     q2, q3, [x3]
    stp     q4, q5, [x4]
    stp     q6, q7, [x5]
    ubfx    x3,  x17, #32, #8
    ubfx    x4,  x17, #40, #8
    ubfx    x5,  x17, #48, #8
    lsr     x14, x17, #56
    add     x3, x2, x3, lsl #2
    add     x4, x2, x4, lsl #2
    add     x5, x2, x5, lsl #2
    add     x2, x2, x14, lsl #2
    add     v20.4s, v15.4s, v17.4s
    add     v21.4s, v15.4s, v18.4s
    add     v22.4s, v15.4s, v19.4s
    ubfx    x7,  x10, #32, #8
    ubfx    x8,  x10, #40, #8
    ubfx    x9,  x10, #48, #8
    lsr     x12, x10, #56
    add     x7,  x15, x7,  lsl #5
    add     x8,  x15, x8,  lsl #5
    add     x9,  x15, x9,  lsl #5
    add     x12, x15, x12, lsl #5
    ldp     q0, q1, [x7]
    ldp     q2, q3, [x8]
    ldp     q4, q5, [x9]
    ldp     q6, q7, [x12]
    add     v0.4s, v0.4s, v15.4s
    add     v1.4s, v1.4s, v15.4s
    add     v2.4s, v2.4s, v20.4s
    add     v3.4s, v3.4s, v20.4s
    add     v4.4s, v4.4s, v21.4s
    add     v5.4s, v5.4s, v21.4s
    add     v6.4s, v6.4s, v22.4s
    add     v7.4s, v7.4s, v22.4s
    stp     q0, q1, [x6]
    stp     q2, q3, [x3]
    stp     q4, q5, [x4]
    stp     q6, q7, [x5]
    b       .Lm1_done

// Mode 1 UTF-8 slow path (non-ASCII block inside a file that has backslashes)
.Lm1_utf8_slow:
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

    // General (8-bit safe!) SWAR backslash bitmask for non-ASCII block -> x4!
    ldp     x3,  x4,  [x0, #-64]
    ldp     x5,  x6,  [x0, #-48]
    ldp     x7,  x8,  [x0, #-32]
    ldp     x9,  x10, [x0, #-16]
    orr     x14, xzr, #0x7f7f7f7f7f7f7f7f
    orr     x15, xzr, #0x8080808080808080
    .macro SWAR_BS_ANY reg, dst, sh
        eor     \reg, \reg, x25
        and     x12, \reg, x14
        add     x12, x12, x14
        orr     x12, x12, \reg
        bic     x12, x15, x12
        mul     x12, x12, x26
        .if \sh == 0
            lsr     \dst, x12, #56
        .elseif \sh == 56
            and     x12, x12, #0xff00000000000000
            orr     \dst, \dst, x12
        .else
            lsr     x12, x12, #56
            orr     \dst, \dst, x12, lsl #\sh
        .endif
    .endm
    SWAR_BS_ANY x3,  x11, 0
    SWAR_BS_ANY x4,  x11, 8
    SWAR_BS_ANY x5,  x11, 16
    SWAR_BS_ANY x6,  x11, 24
    SWAR_BS_ANY x7,  x11, 32
    SWAR_BS_ANY x8,  x11, 40
    SWAR_BS_ANY x9,  x11, 48
    SWAR_BS_ANY x10, x11, 56
    mov     x4, x11
    b       .Lm1_after_bs

// =========================================================================
// MODE 2: UTF-8 + NO-BACKSLASH LOOP
//   UTF-8 (53 NEON ops) + Stage 1A (47 NEON ops, scalar SWAR bs check!) +
//   4-deep ring + Bidir8 CTZ (0 NEON ops!) = 100 NEON ops total!!
// =========================================================================
    .p2align 4
.Lm2_loop:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32

.Lm2_process:
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b

    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4

    // Commuted Keiser-Lemire UTF-8 (53 NEON ops)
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

    // Scalar SWAR backslash existence check (8-bit safe! 0 NEON ops! Saves 5 NEON ops on utf8!)
    ldp     x3,  x4,  [x0, #-64]
    ldp     x5,  x6,  [x0, #-48]
    ldp     x7,  x8,  [x0, #-32]
    ldp     x9,  x10, [x0, #-16]
    orr     x14, xzr, #0x7f7f7f7f7f7f7f7f
    .macro CHK_BS_ANY reg, acc
        eor     \reg, \reg, x25
        and     x12, \reg, x14
        add     x12, x12, x14
        orr     x12, x12, \reg
        and     \acc, \acc, x12
    .endm
    eor     x3, x3, x25
    and     x11, x3, x14
    add     x11, x11, x14
    orr     x11, x11, x3
    CHK_BS_ANY x4,  x11
    CHK_BS_ANY x5,  x11
    CHK_BS_ANY x6,  x11
    CHK_BS_ANY x7,  x11
    CHK_BS_ANY x8,  x11
    CHK_BS_ANY x9,  x11
    CHK_BS_ANY x10, x11
    mvn     x11, x11
    tst     x11, #0x8080808080808080
    b.ne    .Lm2_to_bs

    // 2-mask Stage 1A (39 remaining NEON ops!)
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
    and     x11, x3, x7
    orr     x10, x10, x11
    orr     x10, x10, x9

    // 4-deep ring pop/push
    ldr     x13, [sp, x16]
    str     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24
    mov     x10, x13

    // Pure-scalar SWAR popcount + Branchless Bidir8 CTZ (0 NEON ops!)
    lsr     x9,  x10, #1
    and     x9,  x9,  #0x5555555555555555
    sub     x11, x10, x9
    lsr     x9,  x11, #2
    and     x9,  x9,  #0x3333333333333333
    and     x11, x11, #0x3333333333333333
    add     x11, x11, x9
    add     x11, x11, x11, lsr #4
    and     x11, x11, #0x0f0f0f0f0f0f0f0f
    mul     x17, x11, x29
    lsr     x15, x17, #56
    cmp     x15, #8
    b.hi    .Lm2_flatten_gt8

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

.Lm2_done:
    add     x26, x26, #64
    cmp     x0, x1
    b.lo    .Lm2_loop

.Ltail_check_m2:
    ldr     x4, [sp, #96]
    cbz     x4, .Ldrain_ring_sync_v14
    movi    v0.16b, #0x20
    stp     q0, q0, [sp, #32]
    stp     q0, q0, [sp, #64]
    add     x3, sp, #32
.Lm2_tail_copy:
    ldrb    w5, [x0], #1
    strb    w5, [x3], #1
    subs    x4, x4, #1
    b.ne    .Lm2_tail_copy
    str     xzr, [sp, #96]
    mov     x1, #0
    add     x0, sp, #96
    ldp     q0, q1, [sp, #32]
    ldp     q2, q3, [sp, #64]
    b       .Lm2_process

.Lm2_flatten_gt8:
    dup     v14.4s, w26
    add     w12, w26, #32
    dup     v15.4s, w12
    orr     x14, xzr, #0x0303030303030303
    add     x9, x11, x14
    tst     x9, #0x0808080808080808
    b.ne    .Lm2_flatten_dense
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
    b       .Lm2_done

.Lm2_flatten_dense:
    add     x15, x28, #16384
    mov     v16.16b, v14.16b
    movi    v17.4s, #8
    .macro LUT_D_M2 shift, cshift
        .if \shift == 0
            and     x3, x10, #0xff
        .else
            ubfx    x3, x10, #\shift, #8
        .endif
        add     x4, x15, x3, lsl #5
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
    LUT_D_M2 0, 0
    LUT_D_M2 8, 8
    LUT_D_M2 16, 16
    LUT_D_M2 24, 24
    LUT_D_M2 32, 32
    LUT_D_M2 40, 40
    LUT_D_M2 48, 48
    LUT_D_M2 56, 56
    b       .Lm2_done

.Lm2_to_bs:
    // Sync v14/v15 from x26, load MAGIC into x26, compute general 8-bit bs mask -> x4, jump to .Lm1_after_bs!
    dup     v14.4s, w26
    add     w12, w26, #32
    dup     v15.4s, w12
    movz    x26, #0x4081
    movk    x26, #0x1020, lsl #16
    movk    x26, #0x0408, lsl #32
    movk    x26, #0x0002, lsl #48
    ldp     x3,  x4,  [x0, #-64]
    ldp     x5,  x6,  [x0, #-48]
    ldp     x7,  x8,  [x0, #-32]
    ldp     x9,  x10, [x0, #-16]
    orr     x14, xzr, #0x7f7f7f7f7f7f7f7f
    orr     x15, xzr, #0x8080808080808080
    SWAR_BS_ANY x3,  x11, 0
    SWAR_BS_ANY x4,  x11, 8
    SWAR_BS_ANY x5,  x11, 16
    SWAR_BS_ANY x6,  x11, 24
    SWAR_BS_ANY x7,  x11, 32
    SWAR_BS_ANY x8,  x11, 40
    SWAR_BS_ANY x9,  x11, 48
    SWAR_BS_ANY x10, x11, 56
    mov     x4, x11
    b       .Lm1_after_bs

// =========================================================================
// RING DRAIN: flatten the final 4 masks in ring[0..3]!
// =========================================================================
.Ldrain_ring_sync_v14:
    dup     v14.4s, w26
    add     w12, w26, #32
    dup     v15.4s, w12

.Ldrain_ring:
    mov     x13, #4                 // 4 remaining ring slots
.Ldrain_loop:
    ldr     x10, [sp, x16]
    add     x16, x16, #8
    and     x16, x16, #24

    // Compute byte popcounts into x11
    fmov    d22, x10
    cnt     v22.8b, v22.8b
    fmov    x11, d22

    // Always use dense LUT in drain (4 blocks total — simple, handles all 0..64 bits!)
    add     x15, x28, #16384
    mov     v16.16b, v14.16b
    movi    v17.4s, #8
    LUT_D_M2 0, 0
    LUT_D_M2 8, 8
    LUT_D_M2 16, 16
    LUT_D_M2 24, 24
    LUT_D_M2 32, 32
    LUT_D_M2 40, 40
    LUT_D_M2 48, 48
    LUT_D_M2 56, 56

    add     v14.4s, v14.4s, v30.4s
    add     v15.4s, v15.4s, v30.4s
    subs    x13, x13, #1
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
    add     sp, sp, #272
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
