// Stage 2 kernel, experiment k1: threaded single-pass tape builder.
//
//   int64_t simdjson_stage2_k1(const uint8_t *buf, size_t len, uint32_t *idx, size_t n,
//                              uint64_t *tape, uint8_t *strbuf, const uint64_t *ext,
//                              const uint8_t *tables);
//
//   buf      input; 64 bytes after buf[len) must be readable (any contents)
//   idx      the n structural offsets from the extended Stage 1 (stage1x); idx[n..n+8) writable
//   tape     output, 64-bit words (capacity: 2 words per index + 2)
//   strbuf   decoded bytes of strings that contain escapes (capacity len + 16)
//   ext      ext[0] = backslash bitmap, ext[1] = bs_start (as written by stage1x)
//   tables   1024 bytes: [0,256) value class, [256,512) scalar terminator, [512,768) escape map,
//            [768,1024) hex digit value
//   returns  number of tape words (> 0), or -1 (not JSON), -3 (a string of 16 MB or more)
//
// Tape (tag in the top byte, ASCII):
//   'r' | D          first and last word; D = byte distance between them
//   '[' '{' | D      D = byte distance to the matching close word;  ']' '}' | D likewise
//   '"' | len<<32 | off     escape-free string: len bytes at input offset off
//   'e' | len<<32 | off     decoded string: len bytes at strbuf offset off
//   'l' ; v   int64        'u' ; v   uint64 above INT64_MAX      (2 words)
//   'd' | off ; len        any other number, as text: len bytes at input offset off (2 words)
//   't' 'f' 'n'
//
// No depth stack: while a container is open, its tape slot holds (byte distance back to the
// enclosing open slot) | context, context = 1 inside an array, 2 inside an object, 0 at the root.
//
// Registers: x0 buf  x1 end  x2 idx cursor  x3 idx limit  x4 tape cursor  x5 strbuf cursor
//   x6 bitmap  x7 tables  x8 bs_start  x9 pos  x10 byte  x11-x15 temps  x16 innermost open slot
//   x17 tape base  x19 '"'<<56  x20 'l'<<56  x21 0x30..  x22 0x06..  x23 0xf0..  x24 object jump
//   table  x25 terminator table  x26 6553601  x27 42949672960001  x28 strbuf base
//   v16 '0'  v17 10  v18 bit weights  v19 '\'

    .text
    .p2align 4
    .globl _simdjson_stage2_k1

.macro NEXT
    ldr     w9, [x2], #4
    ldrb    w10, [x0, x9]
.endm

.macro DISPATCH_ARR
    ldrb    w11, [x7, x10]
    ldr     x12, [sp, x11, lsl #3]
    br      x12
.endm

.macro DISPATCH_OBJ
    ldrb    w11, [x7, x10]
    ldr     x12, [x24, x11, lsl #3]
    br      x12
.endm

// 8 digit bytes (values 0..9, most significant in the low byte) in \r -> their value in \r
.macro SWAR8 r, t
    add     \t, \r, \r, lsl #2
    add     \r, \r, \t, lsl #9
    lsr     \r, \r, #8
    and     \r, \r, #0x00ff00ff00ff00ff
    mul     \r, \r, x26
    lsr     \r, \r, #16
    and     \r, \r, #0x0000ffff0000ffff
    mul     \r, \r, x27
    lsr     \r, \r, #32
.endm

// String whose opening quote is at w9; falls through when done.
.macro STRING
    ldr     w11, [x2], #4
    cmp     x11, x8
    b.hi    8f
    sub     w12, w11, w9
    sub     w12, w12, #1
    lsr     w13, w12, #24
    cbnz    w13, .Lfail_long
    add     w9, w9, #1
    orr     x9, x9, x12, lsl #32
    orr     x9, x9, x19
    str     x9, [x4], #8
    b       9f
8:  bl      .Lstring_slow
9:
.endm

// Number starting at w9 with first byte w10; branches to \cont.
.macro NUMBER cont
    cmp     w10, #0x2d
    cset    w11, eq
    add     x12, x0, x9
    add     x12, x12, x11
    ldr     x13, [x12]
    eor     x14, x13, x21
    add     x15, x14, x22
    orr     x15, x15, x14
    and     x15, x15, x23
    rbit    x15, x15
    clz     x15, x15
    lsr     x15, x15, #3                // digits in the first 8 bytes
    sub     w10, w15, #1
    cmp     w10, #7
    b.hs    8f
    lsl     x10, x15, #3
    lsr     x10, x13, x10
    and     x10, x10, #0xff
    ldrb    w10, [x25, x10]
    cbz     w10, 8f                     // not followed by a terminator
    and     w10, w13, #0xff
    cmp     w10, #0x30
    b.eq    7f
6:  lsl     x10, x15, #3
    neg     x10, x10
    lsl     x14, x14, x10
    SWAR8   x14, x10
    cmp     w11, #0
    cneg    x14, x14, ne
    stp     x20, x14, [x4], #16
    b       \cont
7:  cmp     w15, #1                     // leading '0': only a lone, unsigned "0" is an integer here
    ccmp    w11, #0, #0, eq
    b.eq    6b
8:  bl      .Lnumber_slow
    b       \cont
.endm

.macro LIT4 lo, hi, tag, cont
    add     x12, x0, x9
    ldr     x13, [x12]
    movz    w14, #\lo
    movk    w14, #\hi, lsl #16
    cmp     w13, w14
    b.ne    .Lfail
    ubfx    x14, x13, #32, #8
    ldrb    w14, [x25, x14]
    cbz     w14, .Lfail
    movz    x14, #\tag, lsl #48
    str     x14, [x4], #8
    b       \cont
.endm

.macro LIT_FALSE cont
    add     x12, x0, x9
    ldr     x13, [x12]
    movz    x14, #0x6166
    movk    x14, #0x736c, lsl #16
    movk    x14, #0x65, lsl #32
    and     x15, x13, #0xffffffffff
    cmp     x15, x14
    b.ne    .Lfail
    ubfx    x14, x13, #40, #8
    ldrb    w14, [x25, x14]
    cbz     w14, .Lfail
    movz    x14, #0x6600, lsl #48
    str     x14, [x4], #8
    b       \cont
.endm

// Four hex digits at [x12 + \off] -> \dst (w); uses w10, w15, x13 = hex table
.macro HEX4 dst, off
    ldrb    w10, [x12, #\off]
    ldrb    \dst, [x13, x10]
    ldrb    w10, [x12, #\off + 1]
    ldrb    w15, [x13, x10]
    orr     w10, \dst, w15
    add     \dst, w15, \dst, lsl #4
    ldrb    w15, [x12, #\off + 2]
    ldrb    w15, [x13, x15]
    orr     w10, w10, w15
    add     \dst, w15, \dst, lsl #4
    ldrb    w15, [x12, #\off + 3]
    ldrb    w15, [x13, x15]
    orr     w10, w10, w15
    add     \dst, w15, \dst, lsl #4
    tbnz    w10, #7, .Lfail
.endm

_simdjson_stage2_k1:
    sub     sp, sp, #256
    stp     x19, x20, [sp, #128]
    stp     x21, x22, [sp, #144]
    stp     x23, x24, [sp, #160]
    stp     x25, x26, [sp, #176]
    stp     x27, x28, [sp, #192]
    str     x30, [sp, #208]

    add     x10, x2, x3, lsl #2         // idx limit
    stp     w1, w1, [x10]               // 8 sentinel indices = len
    stp     w1, w1, [x10, #8]
    stp     w1, w1, [x10, #16]
    stp     w1, w1, [x10, #24]
    cbz     x3, .Lfail
    mov     x3, x10
    add     x1, x0, x1                  // end of input
    ldp     x6, x8, [x6]                // bitmap, bs_start
    cmn     x8, #1
    b.eq    1f
    lsr     x9, x8, #6                  // x8 := exact position of the first backslash
    ldr     x9, [x6, x9, lsl #3]
    rbit    x9, x9
    clz     x9, x9
    add     x8, x8, x9
1:
    mov     x17, x4
    mov     x16, x4
    add     x4, x4, #8
    mov     x28, x5
    movz    x19, #0x2200, lsl #48
    movz    x20, #0x6c00, lsl #48
    mov     x21, #0x3030303030303030
    mov     x22, #0x0606060606060606
    mov     x23, #0xf0f0f0f0f0f0f0f0
    add     x24, sp, #64
    add     x25, x7, #256
    movz    x26, #0x0001
    movk    x26, #0x0064, lsl #16       // 6553601
    movz    x27, #0x0001
    movk    x27, #0x2710, lsl #32       // 42949672960001
    movi    v16.16b, #0x30
    movi    v17.16b, #10
    movz    x9, #0x0201
    movk    x9, #0x0804, lsl #16
    movk    x9, #0x2010, lsl #32
    movk    x9, #0x8040, lsl #48
    dup     v18.2d, x9
    movi    v19.16b, #0x5c

    // jump tables, indexed by value class: 0 bad, 1 number, 2 string, 3 t, 4 f, 5 n, 6 [, 7 {
    adr     x9, .Lfail
    adr     x10, .La_num
    stp     x9, x10, [sp]
    adr     x10, .Lo_num
    stp     x9, x10, [sp, #64]
    adr     x9, .La_str
    adr     x10, .La_true
    stp     x9, x10, [sp, #16]
    adr     x9, .Lo_str
    adr     x10, .Lo_true
    stp     x9, x10, [sp, #80]
    adr     x9, .La_false
    adr     x10, .La_null
    stp     x9, x10, [sp, #32]
    adr     x9, .Lo_false
    adr     x10, .Lo_null
    stp     x9, x10, [sp, #96]
    adr     x9, .La_lb
    adr     x10, .La_lc
    stp     x9, x10, [sp, #48]
    adr     x9, .Lo_lb
    adr     x10, .Lo_lc
    stp     x9, x10, [sp, #112]

    NEXT
    cmp     w10, #0x5b
    b.eq    .Lr_lb
    cmp     w10, #0x7b
    b.eq    .Lr_lc
    b       .Lroot_scalar

// ------------------------------------------------------------------ arrays
    .p2align 4
.La_lb:
    mov     w11, #1
    b       .Larray_open
.Lo_lb:
    mov     w11, #2
    b       .Larray_open
.Lr_lb:
    mov     w11, #0
.Larray_open:
    cmp     x2, x3                      // a '[' read from the sentinels would loop forever
    b.hi    .Lfail
    sub     x12, x4, x16
    orr     x12, x12, x11
    str     x12, [x4]
    mov     x16, x4
    add     x4, x4, #8
    NEXT
    cmp     w10, #0x5d
    b.eq    .Larr_close
    DISPATCH_ARR

.La_str:
    STRING
    b       .Larray_continue
.La_num:
    NUMBER  .Larray_continue
.La_true:
    LIT4    0x7274, 0x6575, 0x7400, .Larray_continue
.La_null:
    LIT4    0x756e, 0x6c6c, 0x6e00, .Larray_continue
.La_false:
    LIT_FALSE .Larray_continue

    .p2align 4
.Larray_continue:
    NEXT
    cmp     w10, #0x2c
    b.ne    .Larr_not_comma
    NEXT
    DISPATCH_ARR
.Larr_not_comma:
    cmp     w10, #0x5d
    b.ne    .Lfail
.Larr_close:
    ldr     x11, [x16]
    sub     x12, x4, x16
    mov     x13, x12
    movk    x13, #0x5b00, lsl #48
    str     x13, [x16]
    movk    x12, #0x5d00, lsl #48
    str     x12, [x4], #8
.Lscope_end:
    and     x13, x11, #-8
    sub     x16, x16, x13
    cmp     x2, x3                      // a closer read from the sentinels must not be acted on
    b.hi    .Lfail
    tbnz    w11, #0, .Larray_continue
    tbnz    w11, #1, .Lobject_continue
    b       .Ldocument_end

// ------------------------------------------------------------------ objects
    .p2align 4
.La_lc:
    mov     w11, #1
    b       .Lobject_open
.Lo_lc:
    mov     w11, #2
    b       .Lobject_open
.Lr_lc:
    mov     w11, #0
.Lobject_open:
    sub     x12, x4, x16
    orr     x12, x12, x11
    str     x12, [x4]
    mov     x16, x4
    add     x4, x4, #8
    NEXT
    cmp     w10, #0x22
    b.eq    .Lobject_field
    cmp     w10, #0x7d
    b.ne    .Lfail
.Lobj_close:
    ldr     x11, [x16]
    sub     x12, x4, x16
    mov     x13, x12
    movk    x13, #0x7b00, lsl #48
    str     x13, [x16]
    movk    x12, #0x7d00, lsl #48
    str     x12, [x4], #8
    b       .Lscope_end

    .p2align 4
.Lobject_field:
    STRING                              // key
    NEXT
    cmp     w10, #0x3a
    b.ne    .Lfail
    NEXT
    DISPATCH_OBJ

.Lo_str:
    STRING
    b       .Lobject_continue
.Lo_num:
    NUMBER  .Lobject_continue
.Lo_true:
    LIT4    0x7274, 0x6575, 0x7400, .Lobject_continue
.Lo_null:
    LIT4    0x756e, 0x6c6c, 0x6e00, .Lobject_continue
.Lo_false:
    LIT_FALSE .Lobject_continue

    .p2align 4
.Lobject_continue:
    NEXT
    cmp     w10, #0x2c
    b.ne    .Lobj_not_comma
    NEXT
    cmp     w10, #0x22
    b.eq    .Lobject_field
    b       .Lfail
.Lobj_not_comma:
    cmp     w10, #0x7d
    b.eq    .Lobj_close
    b       .Lfail

// ------------------------------------------------------------------ root scalars (rare)
.Lroot_scalar:
    cmp     w10, #0x22
    b.eq    .Lroot_string
    cmp     x2, x3                      // exactly one token
    b.ne    .Lfail
    add     x12, x0, x9
    ldr     x13, [x12]
    movz    w14, #0x7274
    movk    w14, #0x6575, lsl #16
    cmp     w13, w14
    b.eq    .Lroot_true
    movz    w14, #0x756e
    movk    w14, #0x6c6c, lsl #16
    cmp     w13, w14
    b.eq    .Lroot_null
    movz    x14, #0x6166
    movk    x14, #0x736c, lsl #16
    movk    x14, #0x65, lsl #32
    and     x15, x13, #0xffffffffff
    cmp     x15, x14
    b.eq    .Lroot_false
    // number: generic parser, with the end of input acting as a terminator
    cmp     w10, #0x2d
    cset    w11, eq
    add     x12, x12, x11
    mov     w15, #2
    bl      .Lnum_generic
    b       .Ldocument_end
.Lroot_true:
    movz    x14, #0x7400, lsl #48
    mov     x15, #4
    b       .Lroot_lit
.Lroot_null:
    movz    x14, #0x6e00, lsl #48
    mov     x15, #4
    b       .Lroot_lit
.Lroot_false:
    movz    x14, #0x6600, lsl #48
    mov     x15, #5
.Lroot_lit:
    add     x12, x12, x15               // just past the literal
    cmp     x12, x1
    b.hi    .Lfail
    b.eq    1f
    ldrb    w13, [x12]
    ldrb    w13, [x25, x13]
    cbz     w13, .Lfail
1:  str     x14, [x4], #8
    b       .Ldocument_end
.Lroot_string:
    STRING
    // fall through

.Ldocument_end:
    cmp     x2, x3
    b.ne    .Lfail
    sub     x9, x4, x17
    movk    x9, #0x7200, lsl #48
    str     x9, [x17]
    str     x9, [x4], #8
    sub     x0, x4, x17
    lsr     x0, x0, #3
.Lepilogue:
    ldp     x19, x20, [sp, #128]
    ldp     x21, x22, [sp, #144]
    ldp     x23, x24, [sp, #160]
    ldp     x25, x26, [sp, #176]
    ldp     x27, x28, [sp, #192]
    ldr     x30, [sp, #208]
    add     sp, sp, #256
    ret
.Lfail:
    mov     x0, #-1
    b       .Lepilogue
.Lfail_long:
    mov     x0, #-3
    b       .Lepilogue

// ------------------------------------------------------------------ strings that may hold a backslash
// w9 = opening quote, w11 = closing quote, and the next backslash (x8) lies before the closing
// quote: decode the string into strbuf, then advance x8 to the first backslash after it.
// (In valid JSON every backslash is inside a string, so x8 > the opening quote here; if it is
// not, the document is rejected elsewhere and decoding a backslash-free string is harmless.)
.Lstring_slow:
.Lss_escaped:
    add     x12, x0, x9
    add     x12, x12, #1                // source cursor
    add     x11, x0, x11                // source end (the closing quote)
    mov     x14, x5                     // destination cursor
    add     x13, x7, #768               // hex table
.Lu_loop:
    subs    x15, x11, x12               // bytes left
    b.ls    .Lu_done
    ldr     q0, [x12]
    str     q0, [x14]
    cmeq    v1.16b, v0.16b, v19.16b
    shrn    v1.8b, v1.8h, #4
    fmov    x10, d1
    cbnz    x10, .Lu_bs
    cmp     x15, #16                    // no backslash in these 16 bytes: constant-step advance
    b.ls    .Lu_tail
    add     x12, x12, #16
    add     x14, x14, #16
    b       .Lu_loop
.Lu_bs:
    rbit    x10, x10
    clz     x10, x10
    lsr     x10, x10, #2                // bytes before the first backslash
    cmp     x10, x15
    b.hs    .Lu_tail
    add     x12, x12, x10
    add     x14, x14, x10
    ldrb    w10, [x12, #1]              // the escaped character
    add     x15, x7, #512
    ldrb    w15, [x15, x10]
    cmp     w15, #1
    b.ls    .Lu_special
    strb    w15, [x14], #1
    add     x12, x12, #2
    b       .Lu_loop
.Lu_special:
    cbz     w15, .Lfail                 // not an escape
    HEX4    w9, 2
    add     x12, x12, #6
    mov     w10, #0xd800
    sub     w10, w9, w10
    cmp     w10, #0x800
    b.hs    .Lu_encode                  // not a surrogate
    cmp     w10, #0x400
    b.hs    .Lfail                      // lone low surrogate
    ldrh    w15, [x12]
    mov     w9, #0x755c                 // "\u"
    cmp     w15, w9
    b.ne    .Lfail
    lsl     w9, w10, #10                // (high - 0xd800) << 10, parked in the vector-free temp
    fmov    s2, w9
    HEX4    w9, 2
    add     x12, x12, #6
    mov     w10, #0xdc00
    sub     w9, w9, w10
    cmp     w9, #0x400
    b.hs    .Lfail
    fmov    w10, s2
    add     w9, w9, w10
    add     w9, w9, #0x10, lsl #12
.Lu_encode:
    cmp     w9, #0x80
    b.hs    1f
    strb    w9, [x14], #1
    b       .Lu_loop
1:  cmp     w9, #0x800
    b.hs    2f
    lsr     w10, w9, #6
    orr     w10, w10, #0xc0
    strb    w10, [x14], #1
    and     w10, w9, #0x3f
    orr     w10, w10, #0x80
    strb    w10, [x14], #1
    b       .Lu_loop
2:  cmp     w9, #0x10, lsl #12
    b.hs    3f
    lsr     w10, w9, #12
    orr     w10, w10, #0xe0
    strb    w10, [x14], #1
    ubfx    w10, w9, #6, #6
    orr     w10, w10, #0x80
    strb    w10, [x14], #1
    and     w10, w9, #0x3f
    orr     w10, w10, #0x80
    strb    w10, [x14], #1
    b       .Lu_loop
3:  lsr     w10, w9, #18
    orr     w10, w10, #0xf0
    strb    w10, [x14], #1
    ubfx    w10, w9, #12, #6
    orr     w10, w10, #0x80
    strb    w10, [x14], #1
    ubfx    w10, w9, #6, #6
    orr     w10, w10, #0x80
    strb    w10, [x14], #1
    and     w10, w9, #0x3f
    orr     w10, w10, #0x80
    strb    w10, [x14], #1
    b       .Lu_loop
.Lu_tail:
    add     x14, x14, x15
.Lu_done:
    sub     x12, x14, x5                // decoded length
    lsr     x13, x12, #24
    cbnz    x13, .Lfail_long
    sub     x13, x5, x28
    orr     x13, x13, x12, lsl #32
    movz    x10, #0x6500, lsl #48
    orr     x13, x13, x10
    str     x13, [x4], #8
    mov     x5, x14
    // x8 := position of the first backslash at or after the closing quote
    sub     x11, x11, x0                // closing quote offset
    lsr     x12, x11, #6
    ldr     x14, [x6, x12, lsl #3]
    mov     x15, #-1
    lsl     x15, x15, x11
    and     x14, x14, x15
    sub     x13, x1, x0
    sub     x13, x13, #1
    lsr     x13, x13, #6                // last bitmap word
1:  cbnz    x14, 2f
    add     x12, x12, #1
    cmp     x12, x13
    b.hi    3f
    ldr     x14, [x6, x12, lsl #3]
    b       1b
2:  rbit    x14, x14
    clz     x14, x14
    add     x8, x14, x12, lsl #6
    ret
3:  mov     x8, #-1
    ret

// ------------------------------------------------------------------ numbers off the 8-byte fast path
// w9 = position, w11 = 1 if negative, x12 = first byte after the sign. Writes 2 tape words.
.Lnumber_slow:
    ldp     q0, q1, [x12]
    sub     v0.16b, v0.16b, v16.16b
    sub     v1.16b, v1.16b, v16.16b
    cmhi    v0.16b, v17.16b, v0.16b
    cmhi    v1.16b, v17.16b, v1.16b
    and     v0.16b, v0.16b, v18.16b
    and     v1.16b, v1.16b, v18.16b
    addp    v0.16b, v0.16b, v1.16b
    addp    v0.16b, v0.16b, v0.16b
    addp    v0.16b, v0.16b, v0.16b
    fmov    w13, s0
    mvn     x13, x13                    // bit k set: byte k is not a digit (bits >= 32 all set)
    rbit    x14, x13
    clz     x14, x14                    // k1 = length of the integer part
    cmp     w14, #32
    b.hs    .Lnum_generic0
    cbz     w14, .Lfail
    ldrb    w15, [x12]
    cmp     w15, #0x30
    ccmp    w14, #1, #0, eq
    b.hi    .Lfail                      // leading zero
    ldrb    w10, [x12, x14]
    ldrb    w15, [x25, x10]
    cbz     w15, .Lnum_float
    // integer followed by a terminator
    cmp     w14, #16
    b.hi    .Lnum_generic0
    ldr     x13, [x12]
    and     w15, w13, #0xff
    cmp     w15, #0x30
    ccmp    w11, #0, #4, eq
    b.ne    .Lnum_generic0              // "-0"
    eor     x13, x13, x21
    cmp     w14, #8
    b.hi    1f
    lsl     x10, x14, #3
    neg     x10, x10
    lsl     x13, x13, x10
    SWAR8   x13, x10
    b       2f
1:  sub     x15, x14, #8                // digits in the high part
    add     x10, x12, x15
    ldr     x10, [x10]                  // the last 8 digits
    eor     x10, x10, x21
    SWAR8   x10, x9
    lsl     x15, x15, #3
    neg     x15, x15
    lsl     x13, x13, x15
    SWAR8   x13, x9
    movz    x9, #0xe100
    movk    x9, #0x05f5, lsl #16        // 100000000
    madd    x13, x13, x9, x10
2:  cmp     w11, #0
    cneg    x13, x13, ne
    stp     x20, x13, [x4], #16
    ret
.Lnum_float:
    // w14 = q (offset of the byte after the integer part), w10 = that byte
    cmp     w10, #0x2e
    b.ne    1f
    add     w14, w14, #1
    lsr     x15, x13, x14
    rbit    x15, x15
    clz     x15, x15                    // fraction digits
    cbz     w15, .Lnum_frac0
    add     w14, w14, w15
    cmp     w14, #32
    b.hs    .Lnum_generic0
    ldrb    w10, [x12, x14]
1:  orr     w15, w10, #0x20
    cmp     w15, #0x65
    b.ne    2f
    add     w14, w14, #1
    ldrb    w10, [x12, x14]
    sub     w15, w10, #0x2b             // '+' (0x2b) or '-' (0x2d)
    tst     w15, #0xfffffffd
    cinc    w14, w14, eq
    cmp     w14, #32
    b.hs    .Lnum_generic0
    lsr     x15, x13, x14
    rbit    x15, x15
    clz     x15, x15                    // exponent digits
    cbz     w15, .Lfail
    add     w14, w14, w15
    cmp     w14, #32
    b.hs    .Lnum_generic0
    ldrb    w10, [x12, x14]
2:  ldrb    w15, [x25, x10]
    cbz     w15, .Lfail
    movz    x15, #0x6400, lsl #48
    orr     x15, x15, x9
    add     w14, w14, w11
    stp     x15, x14, [x4], #16
    ret
.Lnum_frac0:
    cmp     w14, #32                    // '.' was the last byte of the window: let the generic path decide
    b.hs    .Lnum_generic0
    b       .Lfail

// Generic number parser, bounded by the end of the input.
// x12 = first byte after the sign, w11 = negative. w15 bit 1 = root mode (end of input terminates).
.Lnum_generic0:
    mov     w15, #0
.Lnum_generic:
    fmov    d3, x16                     // x16 (innermost open slot) is used as scratch below
    mov     x13, x12                    // first digit
    mov     x14, #0                     // value
    mov     x9, #10
1:  cmp     x12, x1
    b.hs    .Lng_end_int
    ldrb    w10, [x12]
    sub     w10, w10, #0x30
    cmp     w10, #9
    b.hi    2f
    umulh   x16, x14, x9
    mul     x14, x14, x9
    adds    x14, x14, x10
    cinc    x16, x16, cs
    cmp     x16, #0
    cset    w16, ne
    orr     w15, w15, w16               // bit 0: does not fit in 64 bits (or is not an integer)
    add     x12, x12, #1
    b       1b
.Lng_end_int:
    tbz     w15, #1, .Lng_fail
    sub     x16, x12, x13
    cbz     x16, .Lng_fail
    b       .Lng_checks
2:  sub     x16, x12, x13               // integer digits
    cbz     x16, .Lng_fail
    ldrb    w10, [x12]
    cmp     w10, #0x2e
    b.ne    4f
    orr     w15, w15, #1
    add     x12, x12, #1
    mov     x16, x12
3:  cmp     x12, x1
    b.hs    .Lng_end_frac
    ldrb    w10, [x12]
    sub     w9, w10, #0x30
    cmp     w9, #9
    b.hi    .Lng_frac_done
    add     x12, x12, #1
    b       3b
.Lng_end_frac:
    tbz     w15, #1, .Lng_fail
    cmp     x12, x16
    b.eq    .Lng_fail
    b       .Lng_checks
.Lng_frac_done:
    cmp     x12, x16
    b.eq    .Lng_fail
4:  orr     w9, w10, #0x20
    cmp     w9, #0x65
    b.ne    6f
    orr     w15, w15, #1
    add     x12, x12, #1
    cmp     x12, x1
    b.hs    .Lng_fail
    ldrb    w10, [x12]
    sub     w9, w10, #0x2b              // '+' (0x2b) or '-' (0x2d)
    tst     w9, #0xfffffffd
    cinc    x12, x12, eq
    mov     x16, x12
5:  cmp     x12, x1
    b.hs    .Lng_end_exp
    ldrb    w10, [x12]
    sub     w9, w10, #0x30
    cmp     w9, #9
    b.hi    .Lng_exp_done
    add     x12, x12, #1
    b       5b
.Lng_end_exp:
    tbz     w15, #1, .Lng_fail
    cmp     x12, x16
    b.eq    .Lng_fail
    b       .Lng_checks
.Lng_exp_done:
    cmp     x12, x16
    b.eq    .Lng_fail
6:  ldrb    w9, [x25, x10]              // terminator
    cbz     w9, .Lng_fail
.Lng_checks:
    // leading zero: the first digit is '0' and a second integer digit follows
    ldrb    w9, [x13]
    cmp     w9, #0x30
    b.ne    7f
    ldrb    w10, [x13, #1]
    sub     w10, w10, #0x30
    add     x16, x13, #1
    cmp     x16, x1
    ccmp    w10, #9, #2, lo
    b.ls    .Lng_fail
    cbnz    w11, .Lng_text              // "-0...": not an integer value
7:  tbnz    w15, #0, .Lng_text
    cbnz    w11, 8f
    mov     x9, #0x6c00000000000000     // 'l'
    mov     x10, #0x7500000000000000    // 'u'
    cmp     x14, #0
    csel    x9, x9, x10, ge
    stp     x9, x14, [x4], #16
    b       .Lng_ret
8:  mov     x9, #0x8000000000000000
    cmp     x14, x9
    b.hi    .Lng_text
    neg     x14, x14
    stp     x20, x14, [x4], #16
    b       .Lng_ret
.Lng_text:
    sub     x9, x13, x11                // start of the number text
    sub     x10, x12, x9                // its length
    sub     x9, x9, x0
    movz    x14, #0x6400, lsl #48
    orr     x9, x9, x14
    stp     x9, x10, [x4], #16
.Lng_ret:
    fmov    x16, d3
    ret
.Lng_fail:
    b       .Lfail
