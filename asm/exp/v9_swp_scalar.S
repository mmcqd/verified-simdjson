    .text
    .p2align 4
    .globl _v9_swp_scalar
_v9_swp_scalar:
    sub     sp, sp, #240
    stp     x19, x20, [sp, #80]
    stp     x21, x22, [sp, #96]
    stp     x23, x24, [sp, #112]
    stp     x25, x26, [sp, #128]
    stp     d8,  d9,  [sp, #144]
    stp     d10, d11, [sp, #160]
    stp     d12, d13, [sp, #176]
    stp     d14, d15, [sp, #192]
    stp     x27, x28, [sp, #208]
    stp     x29, x30, [sp, #224]

    mov     x28, x3                 // lut_c0 (+0)
    add     x27, x28, #4096         // lut_c1 (+8)
    add     x30, x28, #8192         // lut_c2 (+16)
    add     x20, x28, #12288        // lut_c3 (+24)

    and     x4,  x1, #63            // tail_rem
    stp     x2,  x4, [sp, #64]      // save out_base, tail_rem
    bic     x5,  x1, #63            // full_bytes
    add     x1,  x0, x5             // end_ptr = buf + full_bytes

    mov     x21, #0                 // prev_esc
    mov     x22, #0                 // prev_in_str
    mov     x23, #0                 // prev_scalar
    mov     x24, #0                 // utf8_prev_inc
    orr     x29, xzr, #0x0101010101010101
    orr     x25, xzr, #0x0000004000000040
    mov     x19, #0                 // prev_mask = 0 (no pending block yet)
    mov     x26, #0                 // base2_lo = (0, 0)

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

    movz    x9, #0x0201
    movk    x9, #0x0804, lsl #16
    movk    x9, #0x2010, lsl #32
    movk    x9, #0x8040, lsl #48
    dup     v24.2d, x9
    movi    v25.16b, #0x0f
    movi    v28.16b, #0x1f
    movi    v29.16b, #0x5c
    movi    v30.16b, #0x60
    movi    d31, #0xffffffffffffffff
    movz    x9, #0x0002
    movk    x9, #0x0020, lsl #16
    fmov    d26, x9
    movz    x10, #0x0100
    movk    x10, #0x1009, lsl #16
    movk    x10, #0x1144, lsl #32
    ins     v26.d[1], x10
    movz    x9, #0x0001
    movk    x9, #0x0826, lsl #16
    movk    x9, #0x5000, lsl #32
    movk    x9, #0x1000, lsl #48
    fmov    d27, x9

    cmp     x0, x1
    b.hs    .Ltail_check_first

    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32
    b       .Lstage1a_only

    .p2align 4
.Lmain_loop:
    lsr     x9,  x19, #1
    and     x9,  x9,  #0x5555555555555555
    sub     x11, x19, x9
    lsr     x9,  x11, #2
    and     x9,  x9,  #0x3333333333333333
    and     x11, x11, #0x3333333333333333
    add     x11, x11, x9
    add     x11, x11, x11, lsr #4
    and     x11, x11, #0x0f0f0f0f0f0f0f0f
    orr     x9,  xzr, #0x0303030303030303
    add     x9,  x11, x9
    mul     x17, x11, x29
    tst     x9,  #0x0808080808080808
    b.ne    .Lmain_flat_dense
    orr     x15, x26, #0x0000002000000020
    and     x3,  x19, #0xff
    add     x3,  x28, x3, lsl #4
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x26
    add     x5,  x5,  x26
    stp     x4,  x5,  [x2]
    ubfx    x3,  x19, #8, #8
    and     x6,  x17, #0xff
    add     x3,  x27, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x26
    add     x5,  x5,  x26
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #16, #8
    ubfx    x6,  x17, #8, #8
    add     x3,  x30, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x26
    add     x5,  x5,  x26
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #24, #8
    ubfx    x6,  x17, #16, #8
    add     x3,  x20, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x26
    add     x5,  x5,  x26
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #32, #8
    ubfx    x6,  x17, #24, #8
    add     x3,  x28, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #40, #8
    ubfx    x6,  x17, #32, #8
    add     x3,  x27, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #48, #8
    ubfx    x6,  x17, #40, #8
    add     x3,  x30, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    stp     x4,  x5,  [x6]
    lsr     x3,  x19, #56
    ubfx    x6,  x17, #48, #8
    add     x3,  x20, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    stp     x4,  x5,  [x6]
    lsr     x12, x17, #56
    add     x2,  x2,  x12, lsl #2
    add     x26, x26, x25
.Lmain_flat_done:
    ldp     q0, q1, [x0], #32
    ldp     q2, q3, [x0], #32
.Lstage1a_only:
    orr     v20.16b, v0.16b, v1.16b
    orr     v21.16b, v2.16b, v3.16b
    orr     v20.16b, v20.16b, v21.16b
    and     v4.16b, v0.16b, v25.16b
    and     v5.16b, v1.16b, v25.16b
    and     v6.16b, v2.16b, v25.16b
    and     v7.16b, v3.16b, v25.16b
    ushr    v0.16b, v0.16b, #4
    ushr    v1.16b, v1.16b, #4
    ushr    v2.16b, v2.16b, #4
    ushr    v3.16b, v3.16b, #4
    fmov    x15, d20
    umov    x16, v20.d[1]
    orr     x15, x15, x16
    orr     x15, x15, x24
    tst     x15, #0x8080808080808080
    b.ne    .Lutf8_slow
.Lstage1a_after_nibbles:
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
    orr     x19, x10, x9          // x19 = new pending structurals mask!
    cmp     x0, x1
    b.lo    .Lmain_loop

    lsr     x9,  x19, #1
    and     x9,  x9,  #0x5555555555555555
    sub     x11, x19, x9
    lsr     x9,  x11, #2
    and     x9,  x9,  #0x3333333333333333
    and     x11, x11, #0x3333333333333333
    add     x11, x11, x9
    add     x11, x11, x11, lsr #4
    and     x11, x11, #0x0f0f0f0f0f0f0f0f
    orr     x9,  xzr, #0x0303030303030303
    add     x9,  x11, x9
    mul     x17, x11, x29
    tst     x9,  #0x0808080808080808
    b.ne    .Lflush_dense
    orr     x15, x26, #0x0000002000000020
    and     x3,  x19, #0xff
    add     x3,  x28, x3, lsl #4
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x26
    add     x5,  x5,  x26
    stp     x4,  x5,  [x2]
    ubfx    x3,  x19, #8, #8
    and     x6,  x17, #0xff
    add     x3,  x27, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x26
    add     x5,  x5,  x26
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #16, #8
    ubfx    x6,  x17, #8, #8
    add     x3,  x30, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x26
    add     x5,  x5,  x26
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #24, #8
    ubfx    x6,  x17, #16, #8
    add     x3,  x20, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x26
    add     x5,  x5,  x26
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #32, #8
    ubfx    x6,  x17, #24, #8
    add     x3,  x28, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #40, #8
    ubfx    x6,  x17, #32, #8
    add     x3,  x27, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    stp     x4,  x5,  [x6]
    ubfx    x3,  x19, #48, #8
    ubfx    x6,  x17, #40, #8
    add     x3,  x30, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    stp     x4,  x5,  [x6]
    lsr     x3,  x19, #56
    ubfx    x6,  x17, #48, #8
    add     x3,  x20, x3, lsl #4
    add     x6,  x2,  x6, lsl #2
    ldp     x4,  x5,  [x3]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    stp     x4,  x5,  [x6]
    lsr     x12, x17, #56
    add     x2,  x2,  x12, lsl #2
    add     x26, x26, x25
    b       .Ltail_check_first

.Ltail_check_first:
    ldr     x4, [sp, #72]         // tail_rem
    cbz     x4, .Lfinish
    movi    v0.16b, #0x20
    stp     q0, q0, [sp]
    stp     q0, q0, [sp, #32]
    mov     x3, sp
.Ltail_copy:
    ldrb    w5, [x0], #1
    strb    w5, [x3], #1
    subs    x4, x4, #1
    b.ne    .Ltail_copy
    str     xzr, [sp, #72]        // tail_rem = 0
    mov     x1,  #0               // cmp x0, x1; b.lo will be false!
    ldp     q0, q1, [sp]
    ldp     q2, q3, [sp, #32]
    b       .Lstage1a_only

.Lfinish:
    fmov    x9,  d12
    umov    x10, v12.d[1]
    orr     x9,  x9, x10
    orr     x9,  x9, x24
    cbnz    x9,  .Lret_utf8_err
    cbnz    x22, .Lret_unclosed
    ldr     x19, [sp, #64]        // out_base
    sub     x0,  x2, x19
    lsr     x0,  x0, #2
.Lepilogue:
    ldp     x19, x20, [sp, #80]
    ldp     x21, x22, [sp, #96]
    ldp     x23, x24, [sp, #112]
    ldp     x25, x26, [sp, #128]
    ldp     d8,  d9,  [sp, #144]
    ldp     d10, d11, [sp, #160]
    ldp     d12, d13, [sp, #176]
    ldp     d14, d15, [sp, #192]
    ldp     x27, x28, [sp, #208]
    ldp     x29, x30, [sp, #224]
    add     sp, sp, #240
    ret
.Lret_unclosed:
    mov     x0, #-1
    b       .Lepilogue
.Lret_utf8_err:
    mov     x0, #-2
    b       .Lepilogue

.Lmain_flat_dense:
    add     x14, x28, #16384
    mov     x15, x26
    orr     x13, xzr, #0x0000000800000008
    and     x3,  x19, #0xff
    add     x3,  x14, x3, lsl #5
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x2]
    stp     x6,  x7,  [x2, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #8, #8
    and     x8,  x17, #0xff
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #16, #8
    ubfx    x8,  x17, #8, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #24, #8
    ubfx    x8,  x17, #16, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #32, #8
    ubfx    x8,  x17, #24, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #40, #8
    ubfx    x8,  x17, #32, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #48, #8
    ubfx    x8,  x17, #40, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    lsr     x3,  x19, #56
    ubfx    x8,  x17, #48, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    lsr     x12, x17, #56
    add     x2,  x2,  x12, lsl #2
    add     x26, x26, x25
    b       .Lmain_flat_done
.Lflush_dense:
    add     x14, x28, #16384
    mov     x15, x26
    orr     x13, xzr, #0x0000000800000008
    and     x3,  x19, #0xff
    add     x3,  x14, x3, lsl #5
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x2]
    stp     x6,  x7,  [x2, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #8, #8
    and     x8,  x17, #0xff
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #16, #8
    ubfx    x8,  x17, #8, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #24, #8
    ubfx    x8,  x17, #16, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #32, #8
    ubfx    x8,  x17, #24, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #40, #8
    ubfx    x8,  x17, #32, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    ubfx    x3,  x19, #48, #8
    ubfx    x8,  x17, #40, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    add     x15, x15, x13
    lsr     x3,  x19, #56
    ubfx    x8,  x17, #48, #8
    add     x3,  x14, x3, lsl #5
    add     x8,  x2,  x8, lsl #2
    ldp     x4,  x5,  [x3]
    ldp     x6,  x7,  [x3, #16]
    add     x4,  x4,  x15
    add     x5,  x5,  x15
    add     x6,  x6,  x15
    add     x7,  x7,  x15
    stp     x4,  x5,  [x8]
    stp     x6,  x7,  [x8, #16]
    lsr     x12, x17, #56
    add     x2,  x2,  x12, lsl #2
    add     x26, x26, x25
    b       .Ltail_check_first

    .p2align 4
.Lutf8_slow:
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
    orr     w13, w13, #0x8000
    csel    x24, x13, xzr, hs
    mov     v13.16b, v3.16b
    b       .Lstage1a_after_nibbles
