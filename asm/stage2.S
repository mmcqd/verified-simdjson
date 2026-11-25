// Stage 2 kernel, experiment k3: threaded single-pass DOM tape builder with full simdjson::dom parity.
//
//   int64_t simdjson_stage2_k3(const uint8_t *buf, size_t len, uint32_t *idx, size_t n,
//                              uint64_t *tape, uint8_t *strbuf, const uint64_t *ext,
//                              const uint8_t *tables);
//
//   buf      input; 64 bytes after buf[len) must be readable (any contents)
//   idx      the n structural offsets from Stage 1; idx[n..n+8) writable (sentinels, see the prologue)
//   tape     output, 64-bit words (capacity: 2 words per index + 2)
//   strbuf   decoded/copied strings, each as [u32 len][len bytes][u8 0x00] (capacity: 3*len + 64)
//   ext      ext[0] = backslash bitmap, ext[1] = bs_start (as written by stage1x); one word
//            past the bitmap's last must be readable (any contents)
//   tables   13392 bytes:
//              [0,256)       value class (8 = '-')
//              [256,512)     scalar terminator
//              [512,768)     escape map
//              [768,1024)    hex digit value
//              [1024,1152)   double(10^0) .. double(10^15) as IEEE-754 binary64
//              [1184,2720)   fast_pow5[-48..+47] at offset 1952 + 16*q
//              [2720,13136)  power_of_five_128 for q in [-342,+308] at offset 8192 + 16*q
//              [13136,13232) NEON constants v18..v23 for unified branchless number parsing
//              [13232,13392) 10^0 .. 10^19 as uint64
//   returns  number of tape words (> 0), or -1 (not JSON / number overflow)
//
// Unescaped control characters (< 0x20) inside strings are rejected HERE, not in Stage 1: every
// string copy folds its bytes into a running minimum (v25), tested once at .Ldocument_end.
//
// Tape (100% binary-identical to simdjson::dom::document):
//   tape[0]          'r' << 56 | nwords
//   tape[nwords-1]   'r' << 56 | 0
//   '[' '{'          (tag << 56) | (min(count, 0xffffff) << 32) | (close_idx + 1)
//   ']' '}'          (tag << 56) | open_idx
//   '"'              ('"' << 56) | strbuf_offset   (at strbuf_offset: u32 len, bytes, u8 0)
//   'l' ; v          int64 (-0 -> 0)               (2 words)
//   'u' ; v          uint64 > INT64_MAX            (2 words)
//   'd' ; bits       IEEE-754 binary64 double      (2 words; Inf rejected with -1)
//   't' 'f' 'n'      booleans and null             (1 word)
//
// No depth stack: while a container is open, its tape slot holds:
//   bits [63:40] = min(parent_count, 0xffffff)
//   bits [39:3]  = (byte distance back to enclosing open slot) >> 3
//   bits [1:0]   = parent context (0 root, 1 array, 2 object)
//
// Registers:
//   x0 buf   x1 end   x2 idx cursor   x3 idx limit   x4 tape cursor   x5 strbuf cursor
//   x6 bitmap   x7 tables   x8 bs_start   x9 pos   x10 byte   x11-x15 temps
//   x16 innermost open slot   x17 tape base   x19 '"'<<56   x20 'l'<<56
//   x21 10^8   x22 10^16   x23 0x00000001000a0064   x24 object jump table   x25 terminator table
//   x26 'd'<<56   x27 &fast_pow5[q=0]   x28 strbuf base   x29 scope_count
//   v16..v23 permanent NEON constants for unified branchless number parsing
//   v24 0x1f   v25 minimum unescaped string byte so far
// Stack: [sp, 0..255] jump tables, [256..351] saved registers, [352..367] string_slow spill,
//        [368..399] 0x00 x 32 and [400..431] 0x20 x 32 (length mask for the short-string check)

    .text
    .p2align 4
    .globl _simdjson_stage2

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

// String whose opening quote is at w9; copies [u32 len][bytes][u8 0] into strbuf and writes
// ('"' << 56) | strbuf_offset to tape. Fast path handles escape-free strings of length <= 32
// inline with 0 scanning; longer or escaped strings go to \slow (.Lstring_slow).
.macro STRING slow
    ldr     w11, [x2], #4               // the closing quote
    cmp     x11, x8
    b.hi    \slow
    sub     w15, w11, w9                // len + 1
    sub     w12, w15, #1                // exact length
    cmp     w12, #32
    b.hi    \slow
    add     x13, x0, x9
    add     x13, x13, #1
    ldp     q0, q1, [x13]
    sub     x10, sp, x12
    ldp     q2, q3, [x10, #400]         // mask[32 - len]: 0x00 x len, then 0x20 (bytes past the string)
    orr     v2.16b, v0.16b, v2.16b
    orr     v3.16b, v1.16b, v3.16b
    umin    v2.16b, v2.16b, v3.16b
    umin    v25.16b, v25.16b, v2.16b    // v25 = minimum string byte so far (tested at .Ldocument_end)
    sub     x14, x5, x28                // strbuf offset
    orr     x14, x14, x19               // ('"' << 56) | strbuf_offset
    str     x14, [x4], #8
    str     w12, [x5], #4
    stp     q0, q1, [x5]
    strb    wzr, [x5, x12]
    add     x5, x5, x15
.endm

// ---- what follows a value. Each handler ends in its own copy, so there is no shared join.
.macro ARR_VALUE                        // next token is an array element
    NEXT
    DISPATCH_ARR
.endm
.macro ARR_COMMA_VALUE                  // skip the index of a ',' already seen, then an element
    add     x29, x29, #1
    ldr     w9, [x2, #4]
    add     x2, x2, #8
    ldrb    w10, [x0, x9]
    DISPATCH_ARR
.endm
.macro ARR_CONT                         // after an array element
    NEXT
    cmp     w10, #0x2c
    b.ne    .Larr_not_comma
    add     x29, x29, #1
    ARR_VALUE
.endm
.macro OBJ_KEY slow, back               // w9 = the key's opening quote
    STRING  \slow
\back:
    NEXT
    cmp     w10, #0x3a
    b.ne    .Lfail
    NEXT
    cmp     w10, #0x22
    b.eq    .Lo_str
    DISPATCH_OBJ
.endm
.macro OBJ_COMMA_KEY slow, back         // skip the index of a ',' already seen, then a key
    add     x29, x29, #1
    ldr     w9, [x2, #4]
    add     x2, x2, #8
    ldrb    w10, [x0, x9]
    cmp     w10, #0x22
    b.ne    .Lfail
    OBJ_KEY \slow, \back
.endm
.macro OBJ_CONT slow, back              // after a member value
    NEXT
    cmp     w10, #0x2c
    b.ne    .Lobj_not_comma
    add     x29, x29, #1
    NEXT
    cmp     w10, #0x22
    b.ne    .Lfail
    OBJ_KEY \slow, \back
.endm
.macro TAIL obj, comma, n
  .if \obj
    .if \comma
    OBJ_COMMA_KEY .Lks\n, .Lkb\n
    .else
    OBJ_CONT .Lks\n, .Lkb\n
    .endif
  .else
    .if \comma
    ARR_COMMA_VALUE
    .else
    ARR_CONT
    .endif
  .endif
.endm
.macro KEY_STUB n
.Lks\n:
    bl      .Lstring_slow
    b       .Lkb\n
.endm

// Inline Eisel-Lemire fast path for x14 = sig (uint64), x13 = exp10 (int64), x11 = neg (0/1).
// Handles exp10 in [-48, +47] (real_exp guaranteed in [863, 1243], never subnormal/Inf)
// and ±0.0 inline; preserves x14, x13, x11, w9 on all bailouts to \slow (.Leisel_lemire_fast).
.macro EISEL_LEMIRE_Q48 slow, zero
    cbz     x14, \zero
    add     x10, x13, #48
    cmp     x10, #95
    b.hi    \slow
    add     x12, x27, x13, lsl #4       // &fast_pow5[exp10]
    ldp     x15, x12, [x12]             // x15 = T_hi, x12 = base_exp
    clz     x10, x14                    // lz
    sub     x12, x12, x10               // base_exp - lz
    fmov    d0, x12                     // park (base_exp - lz)
    lsl     x10, x14, x10               // i = sig << lz
    mul     x12, x10, x15               // lo
    umulh   x15, x10, x15               // hi
    and     x10, x15, #0x1ff
    cmp     x10, #0x1ff
    b.eq    \slow
    lsr     x10, x15, #63               // upperbit (0 or 1)
    lsr     x15, x15, x10               // hi_norm = hi >> upperbit
    cmp     x12, #1                     // ls iff lo <= 1
    and     x12, x15, #0x3ff            // bits [9:0] of hi_norm (preserves flags)
    eor     x12, x12, #0x200            // 0 iff round_bit==1 && bits[8:0]==0 (preserves flags)
    ccmp    x12, #0, #0, ls             // eq iff lo <= 1 && potential midpoint tie
    b.eq    \slow
    fmov    x12, d0                     // (base_exp - 1) - lz
    add     x14, x15, #0x200            // round bit + 1 (hi_norm bit 63 is 0 -> no overflow)
    lsr     x14, x14, #10               // 53-bit rounded mantissa = ((hi_norm >> 9) + 1) >> 1
    add     x12, x12, x10               // real_exp = (base_exp - 1 - lz) + upperbit in [863, 1243]
    add     x12, x12, x14, lsr #53      // mantissa carry-out
    bfi     x14, x12, #52, #11          // pack exponent
    orr     x14, x14, x11, lsl #63      // sign bit
    stp     x26, x14, [x4], #16
.endm

// Unified NEON number parser at w9 (first byte in w10 is '0'..'9' or '-').
//   - Optional '-' handled branchlessly (no pos/neg dispatch split).
//   - 16-byte shrn nibble-mask + 1-register tbl fast path for <=15-byte ints & floats.
//   - 16..21-byte q1 extension for 16..18-digit ints and 15..19-sig-digit floats (incl. 0. + 19 frac).
//   - Scientific notation ('e'/'E' + optional sign + 1..3 digits): parsed branchlessly inline
//     reusing the already-computed significand -> inline EISEL_LEMIRE_Q48.
//   - 19..20 digit ints, >19 sig-digit floats, 4+ digit exponents -> .Lnum_generic0.
.macro NUMBER obj, cont, n0, n1, n2
    add     x12, x0, x9
    cmp     w10, #0x2d                  // '-'?
    cset    x11, eq                     // x11 = neg (0 or 1)
    add     x12, x12, x11               // x12 -> first digit after optional '-'
    ldr     q0, [x12]                   // 16 bytes from first digit
    ldrb    w10, [x12]                  // first integer digit (parallel with ldr q0)
    sub     v2.16b, v0.16b, v16.16b     // digit values 0..9 in [0..9]
    cmhs    v4.16b, v2.16b, v17.16b     // 0xff where NOT a digit
    shrn    v4.8b,  v4.8h,  #4          // 4 bits/byte: 0xf = non-digit, 0x0 = digit
    fmov    x13, d4                     // 64-bit nibble mask for bytes 0..15
    cbz     x13, 91f                    // >= 16 integer digits -> long int path
    rbit    x14, x13
    clz     x14, x14                    // 4 * int_len
    cbz     x14, .Lfail                 // 0 integer digits -> invalid JSON
    lsr     x14, x14, #2                // int_len in [1..15]
    cmp     w10, #0x30                  // leading '0'?
    ccmp    w14, #1, #0, eq             // if first == '0', compare int_len with 1
    b.hi    .Lfail                      // "01", "-00", etc. -> invalid JSON
    ldrb    w15, [x12, x14]             // w15 = byte after integer digits (keep mask in x13!)
    cmp     w15, #0x2e                  // '.'?
    b.eq    4f                          // -> float path

    // ---- Short integer path (1..15 digits): single-register tbl, 0 top-digit overhead
    mov     w13, w15                    // w13 = delimiter byte
    sub     w15, w14, #16               // delta = int_len - 16 in [-15..-1]
    dup     v6.16b, w15
    add     v4.16b, v18.16b, v6.16b     // {0..15} + delta
    tbl     v4.16b, {v2.16b}, v4.16b    // 1-reg tbl!
    mul     v4.16b, v4.16b, v21.16b
    uaddlp  v4.8h,  v4.16b
    mul     v4.8h,  v4.8h,  v22.8h
    uaddlp  v4.4s,  v4.8h
    mul     v4.4s,  v4.4s,  v23.4s
    addp    v4.4s,  v4.4s,  v4.4s       // s0 = hi8, s1 = lo8
    add     x12, x12, x14               // x12 -> terminator / 'e'/'E'
    fmov    x14, d4                     // lo32 = hi8, hi32 = lo8
    lsr     x10, x14, #32               // lo8
    umaddl  x14, w14, w21, x10          // x14 = unsigned 1..15-digit integer
50: cmp     x11, #0
    cneg    x15, x14, ne                // x15 = signed int64 (-0 -> 0)
    cmp     w13, #0x2c                  // ','?
    b.ne    5f
    stp     x20, x15, [x4], #16
    TAIL    \obj, 1, \n0
5:
  .if \obj
    cmp     w13, #0x7d                  // '}'?
    b.ne    51f
    stp     x20, x15, [x4], #16
    add     x2, x2, #4
    b       .Lobj_close
  .else
    cmp     w13, #0x5d                  // ']'?
    b.ne    51f
    stp     x20, x15, [x4], #16
    add     x2, x2, #4
    b       .Larr_close
  .endif
51: ldrb    w10, [x25, x13]
    cbz     w10, 52f
    stp     x20, x15, [x4], #16
    b       \cont
52: orr     w10, w13, #0x20
    cmp     w10, #0x65                  // 'e' or 'E'?
    b.ne    .Lfail
    mov     x13, #0                     // base_exp10 = 0
    b       6f                          // -> inline exponent parser (x14 = sig, x12 -> 'e'/'E')

    // ---- Short float path (<= 15 bytes: int_len + 1 + frac_len <= 15, total digits <= 14)
    // Clinger exact fast path: sig < 10^14 < 2^53 and 10^frac_len <= 10^13 < 2^53 are both
    // exact binary64 doubles, so IEEE-754 fdiv(sig, 10^frac_len) is 100% bit-exact.
4:  lsr     x15, x13, #4                // shift out nibble 0
    lsl     x13, x14, #2                // 4 * int_len in [4..60]
    lsr     x15, x15, x13               // nibble 0 of x15 = first byte after '.'
    cbz     x15, 41f                    // no terminator in bytes 0..15 -> 16..21B float!
    rbit    x15, x15
    clz     x15, x15
    lsr     x13, x15, #2                // x13 = frac_len (0..13)
    cbz     x13, .Lfail                 // "1." with 0 fraction digits -> invalid JSON
    add     x15, x7, #1024              // &pow10_f64[0]
    ldr     d1, [x15, x13, lsl #3]      // exact double(10^frac_len), overlaps NEON reduction
    add     w15, w14, w13               // total_digits = int_len + frac_len (2..14)
    sub     w10, w15, #16               // delta = total_digits - 16 in [-14..-2]
    add     w15, w15, #1                // end2 = total_digits + 1 (3..15)
    dup     v6.16b, w10
    dup     v7.16b, w14                 // dot_pos = int_len
    add     v4.16b, v18.16b, v6.16b     // {0..15} + delta
    cmge    v0.16b, v4.16b,  v7.16b     // -1 where k >= dot_pos
    sub     v4.16b, v4.16b,  v0.16b     // +1 to skip '.'
    tbl     v4.16b, {v2.16b}, v4.16b    // 1-reg tbl!
    mul     v4.16b, v4.16b, v21.16b
    uaddlp  v4.8h,  v4.16b
    mul     v4.8h,  v4.8h,  v22.8h
    uaddlp  v4.4s,  v4.8h
    mul     v4.4s,  v4.4s,  v23.4s
    addp    v4.4s,  v4.4s,  v4.4s       // s0 = hi8, s1 = lo8
    add     x12, x12, x15               // x12 -> terminator / 'e'/'E'
    fmov    x14, d4                     // lo32 = hi8, hi32 = lo8
    lsr     x15, x14, #32               // lo8
    umaddl  x14, w14, w21, x15          // x14 = full 1..14 digit significand
    ldrb    w10, [x12]                  // terminator or 'e'/'E'
    cmp     w10, #0x2c                  // ','? (most common: fall straight through!)
    b.ne    45f
    ucvtf   d0, x14
    fdiv    d0, d0, d1
    fmov    x14, d0
    orr     x14, x14, x11, lsl #63      // sign bit (preserves -0.0)
    stp     x26, x14, [x4], #16
    TAIL    \obj, 1, \n2
45:
  .if \obj
    cmp     w10, #0x7d                  // '}'?
  .else
    cmp     w10, #0x5d                  // ']'?
  .endif
    b.ne    46f
    ucvtf   d0, x14
    fdiv    d0, d0, d1
    fmov    x14, d0
    orr     x14, x14, x11, lsl #63
    stp     x26, x14, [x4], #16
    add     x2, x2, #4
  .if \obj
    b       .Lobj_close
  .else
    b       .Larr_close
  .endif
46: ldrb    w15, [x25, x10]
    cbz     w15, 47f
    ucvtf   d0, x14
    fdiv    d0, d0, d1
    fmov    x14, d0
    orr     x14, x14, x11, lsl #63
    stp     x26, x14, [x4], #16
    b       \cont
47: orr     w15, w10, #0x20
    cmp     w15, #0x65                  // 'e' or 'E'?
    b.ne    .Lfail
    neg     x13, x13                    // base_exp10 = -frac_len
    b       6f                          // -> inline exponent parser (x14 = sig, x12 -> 'e'/'E')

    // ---- Long float path (16..21 bytes: up to 19 sig digits, or 0. + up to 19 frac digits)
41: ldr     q1, [x12, #16]              // bytes 16..31
    sub     v3.16b, v1.16b, v16.16b
    cmhs    v5.16b, v3.16b, v17.16b
    shrn    v5.8b,  v5.8h,  #4
    fmov    x15, d5
    cbz     x15, 9f                     // >= 32 bytes -> generic
    rbit    x15, x15
    clz     x15, x15
    lsr     x15, x15, #2
    add     w15, w15, #16               // w15 = end2 in [16..31]
    cmp     w10, #0x30
    mov     w10, #20
    cinc    w10, w10, eq                // max_end2 = 21 if "0.xxx", else 20
    cmp     w15, w10
    b.hi    9f                          // >19 sig digits (or >=20 frac digits after 0.) -> generic
    sub     w13, w15, w14
    sub     w13, w13, #1                // w13 = frac_len
    cbz     w13, .Lfail                 // "123456789012345." -> invalid JSON
    sub     w10, w15, #20               // delta = end2 - 20 in [-4..+1]
    dup     v6.16b, w10
    dup     v7.16b, w14                 // dot_pos = int_len
    add     v4.16b, v19.16b, v6.16b     // iota_lo + delta
    add     v5.8b,  v20.8b,  v6.8b      // iota_hi + delta
    cmge    v0.16b, v4.16b,  v7.16b
    cmge    v1.8b,  v5.8b,   v7.8b
    sub     v4.16b, v4.16b,  v0.16b
    sub     v5.8b,  v5.8b,   v1.8b
    tbl     v4.16b, {v2.16b, v3.16b}, v4.16b
    tbl     v5.8b,  {v2.16b, v3.16b}, v5.8b
    mul     v4.16b, v4.16b, v21.16b
    uaddlp  v4.8h,  v4.16b
    mul     v4.8h,  v4.8h,  v22.8h
    uaddlp  v4.4s,  v4.8h
    mul     v4.4s,  v4.4s,  v23.4s
    addp    v4.4s,  v4.4s,  v4.4s
    add     x12, x12, x15               // x12 -> terminator / 'e'/'E'
    neg     x13, x13                    // x13 = exp10 = -frac_len
    fmov    x14, d4
    fmov    x10, d5
    lsr     x15, x14, #32
    umaddl  x14, w14, w21, x15          // 16 low digits
    mul     x10, x10, x23
    ubfx    x10, x10, #32, #16          // top3 (0..999)
    madd    x14, x10, x22, x14          // x14 = full 1..19 digit significand
49: ldrb    w10, [x12]                  // terminator or 'e'/'E'
    cmp     w10, #0x2c                  // ','? (fall straight through to Eisel-Lemire!)
    b.ne    20f

21: EISEL_LEMIRE_Q48 24f, 240f
27: TAIL    \obj, 1, \n1

    // ---- Long integer path (16..18 digits)
91: cmp     w10, #0x30                  // leading zero on >=16 digit number -> invalid JSON
    b.eq    .Lfail
    ldr     q1, [x12, #16]
    sub     v3.16b, v1.16b, v16.16b
    cmhs    v5.16b, v3.16b, v17.16b
    shrn    v5.8b,  v5.8h,  #4
    fmov    x13, d5
    cbz     x13, 9f                     // >= 32 digits -> generic
    rbit    x14, x13
    clz     x14, x14
    lsr     x14, x14, #2
    add     w14, w14, #16               // int_len in [16..31]
    ldrb    w13, [x12, x14]             // delimiter byte
    cmp     w13, #0x2e                  // '.' after >=16 int digits -> generic
    b.eq    9f
    cmp     w14, #18
    b.hi    9f                          // 19+ digits -> generic
    sub     w15, w14, #19               // delta in [-3..-1]
    dup     v6.16b, w15
    add     v4.16b, v19.16b, v6.16b
    add     v5.8b,  v20.8b,  v6.8b
    tbl     v4.16b, {v2.16b, v3.16b}, v4.16b
    tbl     v5.8b,  {v2.16b, v3.16b}, v5.8b
    mul     v4.16b, v4.16b, v21.16b
    uaddlp  v4.8h,  v4.16b
    mul     v4.8h,  v4.8h,  v22.8h
    uaddlp  v4.4s,  v4.8h
    mul     v4.4s,  v4.4s,  v23.4s
    addp    v4.4s,  v4.4s,  v4.4s
    add     x12, x12, x14               // x12 -> terminator / 'e'/'E'
    fmov    x15, d4
    fmov    x14, d5
    lsr     x10, x15, #32
    umaddl  x15, w15, w21, x10          // 16 low digits
    mul     x14, x14, x23
    ubfx    x14, x14, #32, #16          // top 2 digits
    madd    x14, x14, x22, x15          // x14 = unsigned 16..18-digit integer
    b       50b

20:
  .if \obj
    cmp     w10, #0x7d                  // '}'?
  .else
    cmp     w10, #0x5d                  // ']'?
  .endif
    b.eq    22f
    ldrb    w15, [x25, x10]
    cbnz    w15, 23f
    orr     w15, w10, #0x20
    cmp     w15, #0x65                  // 'e' or 'E'?
    b.ne    .Lfail

    // ---- Inline branchless 1..3-digit exponent parser at [x12] ('e'/'E')
6:  fmov    d0, x14                     // park sig
    fmov    d1, x13                     // park base_exp10
    ldrb    w10, [x12, #1]!             // advance past 'e'/'E'
    cmp     w10, #0x2d                  // '-'?
    cset    w14, eq                     // w14 = exp_neg
    sub     w15, w10, #0x2b             // '+' (0) or '-' (2)
    tst     w15, #0xfffffffd
    cinc    x12, x12, eq                // x12 -> first exponent digit
    ldr     w12, [x12]                  // 4 bytes at first exponent digit
    and     w15, w12, #0xff
    sub     w15, w15, #0x30             // d0
    cmp     w15, #9
    b.hi    .Lfail                      // 0 exponent digits -> invalid JSON
    ubfx    w10, w12, #8, #8
    sub     w10, w10, #0x30             // d1
    cmp     w10, #9                     // ls iff d1 is digit
    add     w13, w15, w15, lsl #2       // 5 * d0
    add     w13, w10, w13, lsl #1       // 10 * d0 + d1
    csel    w15, w13, w15, ls           // val after 1..2 digits
    cset    w13, ls                     // extra = 1 if d1 digit, else 0
    ubfx    w10, w12, #16, #8
    sub     w10, w10, #0x30             // d2
    cmp     w13, #1
    ccmp    w10, #9, #2, eq             // ls iff (d1 was digit && d2 <= 9)
    add     w10, w10, w15, lsl #1       // d2 + 2*val (flags preserved)
    add     w10, w10, w15, lsl #3       // d2 + 10*val (flags preserved)
    csel    w15, w10, w15, ls           // val after 1..3 digits
    cinc    w13, w13, ls                // extra = 0, 1, or 2
    lsr     w10, w12, #24
    sub     w10, w10, #0x30             // d3
    cmp     w13, #2
    ccmp    w10, #9, #2, eq
    b.ls    9f                          // 4+ exponent digits -> generic
    add     w13, w13, #1
    lsl     w13, w13, #3                // shift = 8, 16, or 24
    lsr     w10, w12, w13
    and     w10, w10, #0xff             // w10 = terminator byte
    cmp     w14, #0
    cneg    x15, x15, ne                // signed explicit exponent
    fmov    x13, d1                     // base_exp10
    add     x13, x13, x15               // total exp10
    fmov    x14, d0                     // sig
    cmp     w10, #0x2c                  // ','?
    b.eq    21b
  .if \obj
    cmp     w10, #0x7d                  // '}'?
  .else
    cmp     w10, #0x5d                  // ']'?
  .endif
    b.eq    22f
    ldrb    w15, [x25, x10]
    cbz     w15, .Lfail
    b       23f

240: lsl    x14, x11, #63
    stp     x26, x14, [x4], #16
    b       27b
24: mov     x10, x13
    bl      .Leisel_lemire_fast
    b       27b

22: EISEL_LEMIRE_Q48 25f, 250f
28: add     x2, x2, #4
  .if \obj
    b       .Lobj_close
  .else
    b       .Larr_close
  .endif
250: lsl    x14, x11, #63
    stp     x26, x14, [x4], #16
    b       28b
25: mov     x10, x13
    bl      .Leisel_lemire_fast
    b       28b

23: EISEL_LEMIRE_Q48 26f, 260f
    b       \cont
260: lsl    x14, x11, #63
    stp     x26, x14, [x4], #16
    b       \cont
26: mov     x10, x13
    bl      .Leisel_lemire_fast
    b       \cont

9:  bl      .Lnum_generic0              // w11 = neg, w9 = start offset in buf
    b       \cont
  .if \obj
    KEY_STUB \n0
    KEY_STUB \n1
    KEY_STUB \n2
  .endif
.endm

.macro LIT4 lo, hi, tag, obj, cont, n0
    add     x12, x0, x9
    ldr     x13, [x12]
    movz    w14, #\lo
    movk    w14, #\hi, lsl #16
    cmp     w13, w14
    b.ne    .Lfail
    ubfx    x15, x13, #32, #8
    movz    x14, #\tag, lsl #48
    str     x14, [x4], #8
    cmp     w15, #0x2c
    b.ne    1f
    TAIL    \obj, 1, \n0
1:  ldrb    w14, [x25, x15]
    cbz     w14, .Lfail
    b       \cont
  .if \obj
    KEY_STUB \n0
  .endif
.endm

.macro LIT_FALSE obj, cont, n0
    add     x12, x0, x9
    ldr     x13, [x12]
    movz    x14, #0x6166
    movk    x14, #0x736c, lsl #16
    movk    x14, #0x65, lsl #32
    and     x15, x13, #0xffffffffff
    cmp     x15, x14
    b.ne    .Lfail
    ubfx    x15, x13, #40, #8
    movz    x14, #0x6600, lsl #48
    str     x14, [x4], #8
    cmp     w15, #0x2c
    b.ne    1f
    TAIL    \obj, 1, \n0
1:  ldrb    w14, [x25, x15]
    cbz     w14, .Lfail
    b       \cont
  .if \obj
    KEY_STUB \n0
  .endif
.endm

// Four hex digits at [x12 + \off] -> \dst (w); uses w2, w3, w10, w15 scratch, x13 = hex table
.macro HEX4 dst, off
    ldr     w10, [x12, #\off]
    and     w2,  w10, #0xff
    ubfx    w3,  w10, #8,  #8
    ubfx    w15, w10, #16, #8
    lsr     w10, w10, #24
    ldrb    w2,  [x13, x2]              // h0 (all 4 L1D lookups issue in parallel)
    ldrb    w3,  [x13, x3]              // h1
    ldrb    w15, [x13, x15]             // h2
    ldrb    w10, [x13, x10]             // h3
    orr     \dst, w2,  w3
    orr     \dst, \dst, w15
    orr     \dst, \dst, w10
    tbnz    \dst, #7,  .Lfail
    orr     w2,  w3,  w2,  lsl #4       // (h0<<4) | h1
    orr     w15, w10, w15, lsl #4       // (h2<<4) | h3
    orr     \dst, w15, w2, lsl #8       // 16-bit code unit
.endm

_simdjson_stage2:
    sub     sp, sp, #432
    stp     x19, x20, [sp, #256]
    stp     x21, x22, [sp, #272]
    stp     x23, x24, [sp, #288]
    stp     x25, x26, [sp, #304]
    stp     x27, x28, [sp, #320]
    stp     x29, x30, [sp, #336]

    cbz     x3, .Lfail
    add     x10, x2, x3, lsl #2         // idx limit
    // 8 sentinel indices = idx[0]. Containers are only entered when the byte at idx[0] is '['
    // or '{', so inside a container every index read past the limit yields an opener: where a
    // value may start it is rejected by the `cmp x2, x3` in ARRAY_OPEN / OBJECT_OPEN, and
    // everywhere else ('"', ',', ':', a closer expected) it is simply the wrong byte. (A
    // sentinel pointing at buf[len] would be at the mercy of the padding: with padding
    // "true,true,..." the literal handler would run past the sentinels and the tape.)
    ldr     w9, [x2]
    stp     w9, w9, [x10]
    stp     w9, w9, [x10, #8]
    stp     w9, w9, [x10, #16]
    stp     w9, w9, [x10, #24]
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
    b       2f
1:  sub     x8, x1, x0                  // no backslash: the end of the input
2:
    mov     x17, x4
    mov     x16, x4
    add     x4, x4, #8
    mov     x28, x5
    movz    x19, #0x2200, lsl #48       // '"' << 56
    movz    x20, #0x6c00, lsl #48       // 'l' << 56
    mov     x29, #0                     // scope_count
    movz    x23, #0x0064                // 100
    movk    x23, #0x000a, lsl #16       // 10 << 16
    movk    x23, #0x0001, lsl #32       // 1 << 32 (top-3-digit magic multiplier)
    add     x24, sp, #128
    add     x25, x7, #256
    movz    x26, #0x6400, lsl #48       // 'd' << 56
    add     x27, x7, #1952              // &fast_pow5[q=0]

    // Permanent NEON constants for unified branchless number parser & string ctrl check
    movi    v16.16b, #0x30
    movi    v17.16b, #10
    movi    v24.16b, #0x1f
    movi    v25.16b, #0xff              // minimum unescaped string byte seen so far
    movi    v0.16b,  #0
    movi    v1.16b,  #0x20
    stp     q0, q0,  [sp, #368]         // [sp+368..399] = 0x00 x 32
    stp     q1, q1,  [sp, #400]         // [sp+400..431] = 0x20 x 32
    add     x10, x7, #3, lsl #12        // x7 + 12288
    add     x10, x10, #848              // x7 + 13136
    ldp     q18, q19, [x10]
    ldp     q20, q21, [x10, #32]
    ldp     q22, q23, [x10, #64]
    ldr     x21, [x10, #160]            // 10^8  (x7 + 13232 + 64)
    ldr     x22, [x10, #224]            // 10^16 (x7 + 13232 + 128)

    // jump tables, indexed by value class:
    //   0 bad, 1 digit, 2 string, 3 t, 4 f, 5 n, 6 [, 7 {, 8 '-' (unified with digit)
    adr     x9, .Lfail
    adr     x10, .La_num
    stp     x9, x10, [sp]
    str     x10, [sp, #64]
    adr     x10, .Lo_num
    stp     x9, x10, [sp, #128]
    str     x10, [sp, #192]
    adr     x9, .La_str
    adr     x10, .La_true
    stp     x9, x10, [sp, #16]
    adr     x9, .Lo_str
    adr     x10, .Lo_true
    stp     x9, x10, [sp, #144]
    adr     x9, .La_false
    adr     x10, .La_null
    stp     x9, x10, [sp, #32]
    adr     x9, .Lo_false
    adr     x10, .Lo_null
    stp     x9, x10, [sp, #160]
    adr     x9, .La_lb
    adr     x10, .La_lc
    stp     x9, x10, [sp, #48]
    adr     x9, .Lo_lb
    adr     x10, .Lo_lc
    stp     x9, x10, [sp, #176]

    NEXT
    cmp     w10, #0x5b
    b.eq    .Lr_lb
    cmp     w10, #0x7b
    b.eq    .Lr_lc
    b       .Lroot_scalar

// ------------------------------------------------------------------ arrays
.macro ARRAY_OPEN ctx
    cmp     x2, x3                      // a '[' read from the sentinels would loop forever
    b.hi    .Lfail
    sub     x12, x4, x16
    add     x12, x12, #\ctx
    mov     w13, #0xffffff
    cmp     x29, x13
    csel    x13, x13, x29, hi
    orr     x12, x12, x13, lsl #40
    str     x12, [x4]
    mov     x16, x4
    add     x4, x4, #8
    NEXT
    cmp     w10, #0x5d
    b.eq    .Larr_empty_close
    mov     x29, #1
    DISPATCH_ARR
.endm

    .p2align 4
.La_lb:
    ARRAY_OPEN 1
.Lo_lb:
    ARRAY_OPEN 2
.Lr_lb:
    ARRAY_OPEN 0

.La_str:
    STRING  .La_str_slow
    NEXT
    cmp     w10, #0x2c
    b.ne    .Larr_not_comma
    add     x29, x29, #1
    NEXT
    cmp     w10, #0x22
    b.eq    .La_str
    DISPATCH_ARR
.La_str_slow:
    bl      .Lstring_slow
    b       .Larray_continue
.La_num:
    NUMBER  0, .Larray_continue
.La_true:
    LIT4    0x7274, 0x6575, 0x7400, 0, .Larray_continue
.La_null:
    LIT4    0x756e, 0x6c6c, 0x6e00, 0, .Larray_continue
.La_false:
    LIT_FALSE 0, .Larray_continue

    .p2align 4
.Larray_continue:
    ARR_CONT
.Larr_not_comma:
    cmp     w10, #0x5d
    b.ne    .Lfail
    b       .Larr_close
.Larr_empty_close:
    mov     x29, #0
.Larr_close:
    ldr     x11, [x16]
    sub     x12, x16, x17
    lsr     x12, x12, #3                // open_idx
    sub     x13, x4, x17
    lsr     x13, x13, #3
    add     x13, x13, #1                // close_idx + 1
    mov     w14, #0xffffff
    cmp     x29, x14
    csel    x14, x14, x29, hi
    orr     x13, x13, x14, lsl #32
    mov     w15, #0x5b
    orr     x13, x13, x15, lsl #56      // '[' << 56 | (cnt << 32) | (close_idx + 1)
    str     x13, [x16]
    movk    x12, #0x5d00, lsl #48       // ']' << 56 | open_idx
    str     x12, [x4], #8
.Lscope_end:
    lsr     x29, x11, #40               // restore parent_count
    ubfx    x13, x11, #3, #37
    sub     x16, x16, x13, lsl #3
    cmp     x2, x3                      // a closer read from the sentinels must not be acted on
    b.hi    .Lfail
    tbnz    w11, #0, .Larray_continue
    tbnz    w11, #1, .Lobject_continue
    b       .Ldocument_end

// ------------------------------------------------------------------ objects
.macro OBJECT_OPEN ctx
    cmp     x2, x3
    b.hi    .Lfail
    sub     x12, x4, x16
    add     x12, x12, #\ctx
    mov     w13, #0xffffff
    cmp     x29, x13
    csel    x13, x13, x29, hi
    orr     x12, x12, x13, lsl #40
    str     x12, [x4]
    mov     x16, x4
    add     x4, x4, #8
    NEXT
    cmp     w10, #0x22
    b.eq    .Lobject_first_field
    b       .Lobj_first_not_key
.endm

    .p2align 4
.La_lc:
    OBJECT_OPEN 1
.Lo_lc:
    OBJECT_OPEN 2
.Lr_lc:
    OBJECT_OPEN 0
.Lobj_first_not_key:
    cmp     w10, #0x7d
    b.ne    .Lfail
    mov     x29, #0
.Lobj_close:
    ldr     x11, [x16]
    sub     x12, x16, x17
    lsr     x12, x12, #3                // open_idx
    sub     x13, x4, x17
    lsr     x13, x13, #3
    add     x13, x13, #1                // close_idx + 1
    mov     w14, #0xffffff
    cmp     x29, x14
    csel    x14, x14, x29, hi
    orr     x13, x13, x14, lsl #32
    mov     w15, #0x7b
    orr     x13, x13, x15, lsl #56      // '{' << 56 | (cnt << 32) | (close_idx + 1)
    str     x13, [x16]
    movk    x12, #0x7d00, lsl #48       // '}' << 56 | open_idx
    str     x12, [x4], #8
    b       .Lscope_end

    .p2align 4
.Lobject_first_field:
    mov     x29, #1
    OBJ_KEY .Lks0, .Lkb0
    KEY_STUB 0

.Lo_str:
    STRING  .Lo_str_slow
    OBJ_CONT .Lks1, .Lkb1
    KEY_STUB 1
.Lo_str_slow:
    bl      .Lstring_slow
    b       .Lobject_continue
.Lo_num:
    NUMBER  1, .Lobject_continue, 2, 3, 4
.Lo_true:
    LIT4    0x7274, 0x6575, 0x7400, 1, .Lobject_continue, 8
.Lo_null:
    LIT4    0x756e, 0x6c6c, 0x6e00, 1, .Lobject_continue, 9
.Lo_false:
    LIT_FALSE 1, .Lobject_continue, 10

    .p2align 4
.Lobject_continue:
    OBJ_CONT .Lks11, .Lkb11
    KEY_STUB 11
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
    STRING  .Lroot_string_slow
    b       .Ldocument_end
.Lroot_string_slow:
    bl      .Lstring_slow
    // fall through

.Ldocument_end:
    cmp     x2, x3
    b.ne    .Lfail
    cmhs    v25.16b, v24.16b, v25.16b   // some string held an unescaped byte < 0x20?
    umaxp   v25.16b, v25.16b, v25.16b
    fmov    x9, d25
    cbnz    x9, .Lfail
    sub     x9, x4, x17
    lsr     x9, x9, #3
    add     x9, x9, #1                  // nwords = close_idx + 1
    movz    x10, #0x7200, lsl #48       // 'r' << 56 | 0
    str     x10, [x4], #8
    orr     x10, x10, x9                // 'r' << 56 | nwords
    str     x10, [x17]
    mov     x0, x9
.Lepilogue:
    ldp     x19, x20, [sp, #256]
    ldp     x21, x22, [sp, #272]
    ldp     x23, x24, [sp, #288]
    ldp     x25, x26, [sp, #304]
    ldp     x27, x28, [sp, #320]
    ldp     x29, x30, [sp, #336]
    add     sp, sp, #432
    ret
.Lfail:
    mov     x0, #-1
    b       .Lepilogue

// ------------------------------------------------------------------ strings: long copy & escapes
// w9 = opening quote, w11 = closing quote, x8 = position of the next backslash (or len).
// Writes [u32 len][decoded bytes][u8 0x00] to strbuf and ('"' << 56) | strbuf_offset to tape.
.Lstring_slow:
    cmp     x2, x3                      // a "closing quote" read from the sentinels: the opening
    b.hi    .Lfail                      // quote was a sentinel too (pad byte '"' past the input)
    cmp     x11, x8
    b.ls    .Lstring_copy_long          // no backslash in it: copy >32 bytes
    stp     x2, x3, [sp, #352]
    add     x12, x0, x9
    add     x12, x12, #1                // source cursor
    add     x11, x0, x11                // source end (closing quote)
    add     x14, x5, #4                 // destination cursor (leave 4B for length prefix)
    add     x15, x0, x8
    cmp     x15, x12
    b.lo    .Lfail                      // a backslash outside every string
    mov     x10, x8
    b       .Lu_find_from
.Lu_seg:                                // x8 = the first backslash at or after the source cursor
    add     x15, x0, x8
    cmp     x15, x11
    csel    x15, x15, x11, lo           // copy up to it, or up to the end of the string
    subs    x10, x15, x12
    b.ls    2f
    mov     x2, x12
    mov     x3, x14
    mov     x12, x15
    add     x14, x14, x10
1:  ldp     q0, q1, [x2], #32
    stp     q0, q1, [x3], #32
    subs    x10, x10, #32
    b.ls    7f
    umin    v25.16b, v25.16b, v0.16b
    umin    v25.16b, v25.16b, v1.16b
    b       1b
7:  add     x13, sp, #368               // last block: r = x10 + 32 bytes (1..32) belong to the segment
    sub     x13, x13, x10               // &mask[32 - r]: 0x00 x r, then 0x20
    ldp     q2, q3, [x13]
    orr     v0.16b, v0.16b, v2.16b
    orr     v1.16b, v1.16b, v3.16b
    umin    v25.16b, v25.16b, v0.16b
    umin    v25.16b, v25.16b, v1.16b
2:  cmp     x12, x11
    b.hs    .Lu_done
    ldrb    w10, [x12, #1]              // the escaped character
    add     x15, x7, #512
    ldrb    w15, [x15, x10]
    cmp     w15, #1
    b.ls    .Lu_special
    strb    w15, [x14], #1
    add     x12, x12, #2
    mov     w10, #3                     // drop this backslash and the character it escapes
    lsl     x10, x10, x8
    bics    x9, x9, x10
    b.eq    .Lu_find                    // word used up: look further by position
    rbit    x10, x9
    clz     x10, x10
    and     x8, x8, #-64
    add     x8, x8, x10
    b       .Lu_seg
.Lu_find:                               // x8 := the first backslash at or after the source cursor
    sub     x10, x12, x0
.Lu_find_from:                          // ... at or after position x10
    lsr     x13, x10, #6
    add     x15, x6, x13, lsl #3
    ldp     x15, x2, [x15]              // this bitmap word and the next
    mov     x8, #-1
    lsl     x8, x8, x10
    ands    x15, x15, x8
    csel    x15, x15, x2, ne
    cinc    x13, x13, eq
    cbz     x15, 3f
4:  mov     x9, x15
    rbit    x15, x15
    clz     x15, x15
    add     x8, x15, x13, lsl #6
    b       .Lu_seg
3:  sub     x10, x1, x0                 // nothing in two words: scan on, up to the last word
    sub     x10, x10, #1
    lsr     x10, x10, #6
6:  add     x13, x13, #1
    cmp     x13, x10
    b.hi    5f
    ldr     x15, [x6, x13, lsl #3]
    cbz     x15, 6b
    b       4b
5:  sub     x8, x1, x0                  // none: the end of the input
    b       .Lu_seg
.Lu_special:
    cbz     w15, .Lfail                 // not an escape
    add     x13, x7, #768               // hex table (stays live across consecutive \uXXXX loop)
.Lu_u_loop:
    HEX4    w9, 2
    add     x12, x12, #6
    mov     w10, #0xd800
    sub     w10, w9, w10
    cmp     w10, #0x800
    b.lo    .Lu_surrogate               // 0xd800..0xdfff -> surrogate pair
    cmp     w9, #0x800
    b.lo    .Lu_utf8_1or2               // < 0x800 -> 1-byte or 2-byte UTF-8
    // 3-byte UTF-8 (0x0800..0xffff BMP non-surrogate): single 32-bit store (strbuf has >=64B slack)
    lsr     w2,  w9, #12
    orr     w2,  w2, #0xe0              // b0
    ubfx    w3,  w9, #6, #6
    orr     w3,  w3, #0x80              // b1
    and     w15, w9, #0x3f
    orr     w15, w15, #0x80             // b2
    orr     w10, w2,  w3,  lsl #8
    orr     w10, w10, w15, lsl #16
    str     w10, [x14]
    add     x14, x14, #3
    ldrh    w10, [x12]
    mov     w2,  #0x755c                // "\u"
    cmp     w10, w2
    b.eq    .Lu_u_loop                  // tight-loop consecutive \uXXXX without touching bitmap!
    b       .Lu_find
.Lu_surrogate:
    cmp     w10, #0x400
    b.hs    .Lfail                      // lone low surrogate
    ldrh    w15, [x12]
    mov     w9, #0x755c                 // "\u"
    cmp     w15, w9
    b.ne    .Lfail
    lsl     w9, w10, #10
    fmov    s2, w9
    HEX4    w9, 2
    add     x12, x12, #6
    mov     w10, #0xdc00
    sub     w9, w9, w10
    cmp     w9, #0x400
    b.hs    .Lfail
    fmov    w10, s2
    add     w9, w9, w10
    add     w9, w9, #0x10, lsl #12      // 0x10000..0x10ffff -> always 4-byte UTF-8
    lsr     w2,  w9, #18
    orr     w2,  w2, #0xf0              // b0
    ubfx    w3,  w9, #12, #6
    orr     w3,  w3, #0x80              // b1
    ubfx    w15, w9, #6, #6
    orr     w15, w15, #0x80             // b2
    and     w10, w9, #0x3f
    orr     w10, w10, #0x80             // b3
    orr     w2,  w2,  w3,  lsl #8
    orr     w15, w15, w10, lsl #8
    orr     w10, w2,  w15, lsl #16
    str     w10, [x14], #4
    ldrh    w10, [x12]
    mov     w2,  #0x755c
    cmp     w10, w2
    b.eq    .Lu_u_loop
    b       .Lu_find
.Lu_utf8_1or2:
    cmp     w9, #0x80
    b.hs    1f
    strb    w9, [x14], #1
    ldrh    w10, [x12]
    mov     w2,  #0x755c
    cmp     w10, w2
    b.eq    .Lu_u_loop
    b       .Lu_find
1:  lsr     w2,  w9, #6
    orr     w2,  w2, #0xc0
    and     w3,  w9, #0x3f
    orr     w3,  w3, #0x80
    orr     w10, w2, w3, lsl #8
    strh    w10, [x14], #2
    ldrh    w10, [x12]
    mov     w2,  #0x755c
    cmp     w10, w2
    b.eq    .Lu_u_loop
    b       .Lu_find
.Lu_done:
    sub     x12, x14, x5
    sub     x12, x12, #4                // decoded length
    str     w12, [x5]                   // 4-byte length prefix
    strb    wzr, [x14], #1              // NUL terminator
    sub     x13, x5, x28                // offset in strbuf
    orr     x13, x13, x19               // ('"' << 56) | offset
    str     x13, [x4], #8
    mov     x5, x14
    ldp     x2, x3, [sp, #352]
    ret

.Lstring_copy_long:                     // w9 = opening quote, w11 = closing quote, w12 = len > 32
    sub     x13, x5, x28                // strbuf offset
    orr     x13, x13, x19               // ('"' << 56) | offset
    str     x13, [x4], #8
    str     w12, [x5], #4
    add     x13, x0, x9
    add     x13, x13, #1                // src
    mov     x14, x5                     // dst
    add     x5, x5, x12
    add     x10, x13, x12
    ldp     q2, q3, [x10, #-32]         // the string's last 32 bytes (len > 32)
    umin    v2.16b, v2.16b, v3.16b
    sub     x15, x12, #32
1:  ldp     q0, q1, [x13], #32          // full blocks strictly inside the string
    stp     q0, q1, [x14], #32
    umin    v2.16b, v2.16b, v0.16b
    umin    v2.16b, v2.16b, v1.16b
    subs    x15, x15, #32
    b.hi    1b
    ldp     q0, q1, [x13]               // the remaining 1..32 bytes (over-copy)
    stp     q0, q1, [x14]
    umin    v25.16b, v25.16b, v2.16b
    strb    wzr, [x5], #1               // NUL terminator & advance x5
    ret

// ------------------------------------------------------------------ Eisel-Lemire binary64 converter
// Inputs:
//   x14 = significand (uint64, exact decimal mantissa)
//   x10 = exp10 (int64, must be in [-342, +308])
//   w11 = neg (0 or 1)
//   w9  = start offset of number in buf (preserved, used if bailing to exact fallback)
//   x13 = caller's terminator byte (preserved!)
// Writes ('d' << 56, ieee754_bits) to [x4], #16. Jumps to .Lfail on overflow to Inf.
    .p2align 4
.Leisel_lemire_fast:
    lsl     x11, x11, #63               // sign bit in bit 63
    cbz     x14, .Lel_zero
    cmn     x10, #342
    b.lt    .Lel_zero                   // sig < 10^19, exp10 <= -343 -> strictly < 10^-324 -> ±0.0
    cmp     x10, #308
    b.gt    .Lfail                      // sig >= 1, exp10 >= 309 -> >= 10^309 -> Inf (reject)
    fmov    d1, x11                     // park sign bit
    clz     x11, x14                    // lz
    lsl     x14, x14, x11               // i = sig << lz (MSB = 1)
    movz    x12, #0x526a                // 217706 = 152170 + 65536 = 0x3526a
    movk    x12, #0x0003, lsl #16
    mul     x12, x10, x12
    asr     x12, x12, #16
    add     x12, x12, #1087             // 1024 + 63
    sub     x12, x12, x11               // exponent - lz
    add     x15, x7, #2, lsl #12        // &power_of_five_128[q=0] (x7 + 8192)
    add     x15, x15, x10, lsl #4       // &power_of_five_128[exp10]
    fmov    d0, x10                     // park exp10
    ldr     x10, [x15]                  // T_hi
    fmov    d2, x15                     // park &entry
    mul     x15, x14, x10               // lo = (i * T_hi) mod 2^64
    umulh   x11, x14, x10               // hi = (i * T_hi) >> 64
    and     x10, x11, #0x1ff
    cmp     x10, #0x1ff
    b.eq    .Lel_second_prod
.Lel_have_prod:
    lsr     x10, x11, #63               // upperbit (0 or 1)
    add     x14, x10, #9                // shift = upperbit + 9
    lsr     x14, x11, x14               // 54-bit mantissa (MSB at bit 53)
    eor     x10, x10, #1                // 1 ^ upperbit
    subs    x12, x12, x10               // real_exponent
    b.le    .Lel_subnormal
    cmp     x15, #1
    b.ls    .Lel_check_tie
.Lel_round:
    and     x10, x14, #1
    add     x14, x14, x10
    lsr     x14, x14, #1                // 53-bit mantissa
    tbnz    x14, #53, .Lel_mant_ovf
.Lel_pack:
    cmp     x12, #2046
    b.gt    .Lfail                      // overflow to Inf -> reject
    bic     x14, x14, #(1 << 52)
    bfi     x14, x12, #52, #11
    fmov    x11, d1                     // sign bit
    orr     x14, x14, x11
    movz    x10, #0x6400, lsl #48       // 'd' << 56
    stp     x10, x14, [x4], #16
    ret
.Lel_zero:
    movz    x10, #0x6400, lsl #48
    stp     x10, x11, [x4], #16
    ret
.Lel_second_prod:
    fmov    x10, d2
    ldr     x10, [x10, #8]              // T_lo
    umulh   x10, x14, x10               // second.high
    adds    x15, x15, x10
    adc     x11, x11, xzr
    // If still ambiguous ((hi & 0x1ff) == 0x1ff && lo >= -2), bail to exact fallback
    and     x10, x11, #0x1ff
    cmp     x10, #0x1ff
    b.ne    .Lel_have_prod
    cmn     x15, #2
    b.hs    .Lfloat_exact_fallback
    b       .Lel_have_prod
.Lel_subnormal:
    cmn     x12, #54                    // real_exponent < -54 -> definitely 0.0
    b.lt    1f
    b       .Lfloat_exact_fallback      // exact subnormal rounding
1:  fmov    x11, d1
    b       .Lel_zero
.Lel_check_tie:
    // Only a potential tie if round bit (bit 0 of 54-bit mantissa) is 1 and all lower bits of hi are 0
    tbz     x14, #0, .Lel_round
    lsr     x10, x11, #63
    add     x10, x10, #9
    lsl     x10, x14, x10
    cmp     x10, x11
    b.ne    .Lel_round
    fmov    x10, d0                     // exp10
    tbnz    x10, #63, .Lfloat_exact_fallback  // q < 0 exact/near midpoint -> exact fallback
    cmp     x10, #23
    b.gt    .Lel_round                  // q > 23 cannot be an exact midpoint
    cbnz    x15, .Lel_round             // lo == 1 > 0 -> strictly above midpoint
    // Exact midpoint (q in [0, 23], lo == 0): round to even
    and     x10, x14, #3
    cmp     x10, #1
    b.ne    .Lel_round
    bic     x14, x14, #1
    b       .Lel_round
.Lel_mant_ovf:
    mov     x14, #(1 << 52)
    add     x12, x12, #1
    b       .Lel_pack

// ------------------------------------------------------------------ Generic number parser
// w9 = start offset in buf, w11 = neg (0 or 1), w15 bit 1 = root mode (end of input terminates).
// Validates full JSON number syntax, handles 16..20 digit integers, rejects integer overflow,
// handles scientific notation via Eisel-Lemire, and delegates >19 sig-digit floats to exact fallback.
.Lnum_generic0:
    mov     w15, #0
.Lnum_generic:
    sub     sp, sp, #64
    stp     x19, x20, [sp, #0]
    stp     x21, x22, [sp, #16]
    stp     x23, x30, [sp, #32]
    // Locals:
    //   x19 = cursor p      x20 = first_int_digit     x21 = sig / int_val (uint64)
    //   x22 = frac_exp      x23 = sig_cnt (0..20; 20 = >19 nonzero sig digits)
    //   w11 = neg (0/1)     w15 = flags (bit 0: is_float, bit 1: root_mode, bit 2: int_ovf)
    add     x19, x0, x9
    add     x19, x19, x11               // p = first digit after optional '-'
    mov     x20, x19
    mov     x21, #0
    mov     x22, #0
    mov     x23, #0
    mov     x14, #10
1:  cmp     x19, x1
    b.hs    .Lng_end_int
    ldrb    w10, [x19]
    sub     w12, w10, #0x30
    cmp     w12, #9
    b.hi    2f
    umulh   x13, x21, x14
    mul     x21, x21, x14
    adds    x21, x21, x12
    cinc    x13, x13, cs
    cmp     x13, #0
    cset    w13, ne
    orr     w15, w15, w13, lsl #2       // bit 2: integer overflowed 64 bits
    add     x19, x19, #1
    b       1b
.Lng_end_int:
    tbz     w15, #1, .Lng_fail
    sub     x13, x19, x20
    cbz     x13, .Lng_fail
    b       .Lng_checks
2:  sub     x13, x19, x20               // int_digits
    cbz     x13, .Lng_fail
    // Initialize float sig_cnt from int part if needed
    cmp     x21, #0
    csel    x23, xzr, x13, eq           // sig_cnt = (int_val == 0) ? 0 : int_digits
    cmp     x13, #19
    b.ls    21f
    mov     x23, #20                    // >19 integer digits -> fallback if float
21: cmp     w10, #0x2e                  // '.'?
    b.ne    4f
    orr     w15, w15, #1                // is_float = 1
    add     x19, x19, #1
    mov     x13, x19                    // first frac digit
3:  cmp     x19, x1
    b.hs    .Lng_end_frac
    ldrb    w10, [x19]
    sub     w12, w10, #0x30
    cmp     w12, #9
    b.hi    .Lng_frac_done
    // Accumulate significant digits into x21 (up to 19)
    cmp     x23, #19
    b.hs    31f
    cbnz    x23, 30f
    // Still leading zeros: if d == 0 just decrement frac_exp
    sub     x22, x22, #1
    cbz     w12, 32f
    mov     x21, x12
    mov     x23, #1
    b       32f
30: mul     x21, x21, x14
    add     x21, x21, x12
    add     x23, x23, #1
    sub     x22, x22, #1
    b       32f
31: // Already have 19 sig digits: mark >19 if nonzero
    cbz     w12, 32f
    mov     x23, #20
32: add     x19, x19, #1
    b       3b
.Lng_end_frac:
    tbz     w15, #1, .Lng_fail
    cmp     x19, x13
    b.eq    .Lng_fail
    b       .Lng_checks
.Lng_frac_done:
    cmp     x19, x13
    b.eq    .Lng_fail
4:  orr     w12, w10, #0x20
    cmp     w12, #0x65                  // 'e' or 'E'?
    b.ne    6f
    orr     w15, w15, #1                // is_float = 1
    add     x19, x19, #1
    cmp     x19, x1
    b.hs    .Lng_fail
    ldrb    w10, [x19]
    cmp     w10, #0x2d                  // '-'
    cset    w12, eq
    sub     w14, w10, #0x2b             // '+' (0x2b) or '-' (0x2d)
    tst     w14, #0xfffffffd
    cinc    x19, x19, eq
    mov     x13, x19                    // first exp digit
    fmov    d4, x12                     // park exp_neg
    mov     x12, #0                     // exp_abs (clamped at 10^15)
    ldr     x14, [x7, #13352]           // 10^15 as uint64 (pow10_u64[15])
51: cmp     x19, x1
    b.hs    .Lng_end_exp_val
    ldrb    w10, [x19]
    sub     w10, w10, #0x30
    cmp     w10, #9
    b.hi    .Lng_exp_done_val
    cmp     x12, x14
    b.hs    52f
    add     x12, x12, x12, lsl #2       // *5
    add     x12, x10, x12, lsl #1       // *10 + d
52: add     x19, x19, #1
    b       51b
.Lng_end_exp:
    // unreachable directly, handled by .Lng_end_exp_val
.Lng_end_exp_val:
    tbz     w15, #1, .Lng_fail
    cmp     x19, x13
    b.eq    .Lng_fail
    fmov    x14, d4                     // exp_neg
    cmp     x14, #0
    cneg    x12, x12, ne
    add     x22, x22, x12               // exp10 = frac_exp + explicit_exp
    b       .Lng_checks
.Lng_exp_done_val:
    cmp     x19, x13
    b.eq    .Lng_fail
    fmov    x14, d4
    cmp     x14, #0
    cneg    x12, x12, ne
    add     x22, x22, x12
    ldrb    w10, [x19]                  // reload terminator byte
6:  ldrb    w12, [x25, x10]             // terminator check
    cbz     w12, .Lng_fail
.Lng_checks:
    // Leading zero check: first int digit is '0' and a second int digit follows
    ldrb    w12, [x20]
    cmp     w12, #0x30
    b.ne    7f
    add     x13, x20, #1
    cmp     x13, x1
    b.hs    7f
    ldrb    w12, [x13]
    sub     w12, w12, #0x30
    cmp     w12, #9
    b.ls    .Lng_fail
7:  tbnz    w15, #0, .Lng_float
    // Pure integer: reject if > UINT64_MAX or < INT64_MIN (matches simdjson::dom)
    tbnz    w15, #2, .Lng_fail
    cbnz    w11, 8f
    movz    x12, #0x6c00, lsl #48       // 'l'
    movz    x13, #0x7500, lsl #48       // 'u'
    cmp     x21, #0
    csel    x12, x12, x13, ge
    stp     x12, x21, [x4], #16
    b       .Lng_ret
8:  mov     x12, #0x8000000000000000
    cmp     x21, x12
    b.hi    .Lng_fail
    neg     x21, x21
    movz    x12, #0x6c00, lsl #48       // 'l' (also handles -0 -> 0)
    stp     x12, x21, [x4], #16
    b       .Lng_ret
.Lng_float:
    // Float: x21 = sig, x22 = exp10, x23 = sig_cnt (20 means >19 nonzero sig digits), w11 = neg
    cmp     x23, #19
    b.hi    .Lng_float_fallback
    cbz     x21, .Lng_float_zero
    // Check exp10 in [-342, +308]
    cmn     x22, #342
    b.lt    .Lng_float_zero             // sig < 10^19, exp10 <= -343 -> strictly < 10^-324 -> ±0.0
    cmp     x22, #308
    b.gt    .Lng_fail                   // sig >= 1, exp10 >= 309 -> >= 10^309 -> Inf (reject)
    // Call .Leisel_lemire_fast (restore x19..x23 first? Need x14=sig, x10=exp10, w11=neg, w9=pos)
    // Note: if .Leisel_lemire_fast jumps to .Lfail, sp MUST be k3's frame!
    // So restore our 64-byte frame BEFORE tail-calling .Leisel_lemire_fast!
    mov     x14, x21
    mov     x10, x22
    ldp     x19, x20, [sp, #0]
    ldp     x21, x22, [sp, #16]
    ldp     x23, x30, [sp, #32]
    add     sp, sp, #64
    b       .Leisel_lemire_fast
.Lng_float_zero:
    lsl     x11, x11, #63
    movz    x12, #0x6400, lsl #48
    stp     x12, x11, [x4], #16
    b       .Lng_ret
.Lng_float_fallback:
    // Tail-call .Lfloat_exact_fallback after restoring our frame so sp == k3's sp!
    ldp     x19, x20, [sp, #0]
    ldp     x21, x22, [sp, #16]
    ldp     x23, x30, [sp, #32]
    add     sp, sp, #64
    b       .Lfloat_exact_fallback
.Lng_ret:
    ldp     x19, x20, [sp, #0]
    ldp     x21, x22, [sp, #16]
    ldp     x23, x30, [sp, #32]
    add     sp, sp, #64
    ret
.Lng_fail:
    ldp     x19, x20, [sp, #0]
    ldp     x21, x22, [sp, #16]
    ldp     x23, x30, [sp, #32]
    add     sp, sp, #64
    b       .Lfail

// ------------------------------------------------------------------ Exact IEEE-754 big-int fallback
// Entered via tail-branch from .Leisel_lemire_fast or .Lnum_generic (with sp == k3's frame,
// x30 == caller return address, w9 == start offset of valid JSON float in buf, x13 == terminator).
// Computes the 100% exact round-to-nearest-even binary64 double for ANY valid JSON float string,
// writes ('d' << 56, bits) to [x4], #16, and returns to x30 (or restores frame and jumps to .Lfail
// if the rounded value overflows to Infinity).
//
// Stack layout (2048 bytes):
//   [sp + 0    .. 111]  saved x9,x13, x19..x30
//   [sp + 112  .. 143]  neg (112), shift2 (120), eb (128), exp2 (136)
//   [sp + 160  .. 511]  N[44] (44 x uint64)
//   [sp + 512  .. 863]  D[44] (44 x uint64)
//   [sp + 864  .. 1215] T[44] (44 x uint64)
//   [sp + 1216 .. 1999] digs[784] (decimal digits 0..9, up to 769 used)
.Lfloat_exact_fallback:
    sub     sp, sp, #2048
    stp     x9,  x13, [sp, #0]
    stp     x19, x20, [sp, #16]
    stp     x21, x22, [sp, #32]
    stp     x23, x24, [sp, #48]
    stp     x25, x26, [sp, #64]
    stp     x27, x28, [sp, #80]
    stp     x29, x30, [sp, #96]

    // Step 1: Parse valid JSON float at buf + w9 into digs[0..nd-1], nd, truncated, exp10, neg
    add     x19, x0, x9                 // p
    mov     x20, #0                     // neg
    ldrb    w10, [x19]
    cmp     w10, #0x2d
    b.ne    1f
    mov     x20, #1
    add     x19, x19, #1
1:  str     x20, [sp, #112]             // save neg
    add     x21, sp, #1216              // digs base
    mov     x22, #0                     // nd (0..768)
    mov     x23, #0                     // truncated (0/1)
    mov     x24, #0                     // frac_exp
    // Integer digits
2:  cmp     x19, x1
    b.hs    .Lfb_parsed
    ldrb    w10, [x19]
    sub     w11, w10, #0x30
    cmp     w11, #9
    b.hi    3f
    cbnz    x22, 21f
    cbz     w11, 23f                    // skip leading zero
21: cmp     x22, #768
    b.hs    22f
    strb    w11, [x21, x22]
    add     x22, x22, #1
    b       23f
22: add     x24, x24, #1
    cbz     w11, 23f
    mov     x23, #1
23: add     x19, x19, #1
    b       2b
    // Fraction digits
3:  cmp     w10, #0x2e
    b.ne    4f
    add     x19, x19, #1
30: cmp     x19, x1
    b.hs    .Lfb_parsed
    ldrb    w10, [x19]
    sub     w11, w10, #0x30
    cmp     w11, #9
    b.hi    4f
    cbnz    x22, 31f
    sub     x24, x24, #1
    cbz     w11, 33f                    // leading zero after '.'
    strb    w11, [x21]
    mov     x22, #1
    b       33f
31: cmp     x22, #768
    b.hs    32f
    strb    w11, [x21, x22]
    add     x22, x22, #1
    sub     x24, x24, #1
    b       33f
32: cbz     w11, 33f
    mov     x23, #1
33: add     x19, x19, #1
    b       30b
    // Exponent digits
4:  orr     w11, w10, #0x20
    cmp     w11, #0x65
    b.ne    .Lfb_parsed
    add     x19, x19, #1
    cmp     x19, x1
    b.hs    .Lfb_parsed
    ldrb    w10, [x19]
    cmp     w10, #0x2d
    cset    x25, eq                     // exp_neg
    sub     w11, w10, #0x2b             // '+' (0x2b) or '-' (0x2d)
    tst     w11, #0xfffffffd
    cinc    x19, x19, eq
    mov     x26, #0                     // exp_abs
    ldr     x27, [x7, #13352]           // 10^15 clamp, as uint64 (pow10_u64[15])
40: cmp     x19, x1
    b.hs    42f
    ldrb    w10, [x19]
    sub     w11, w10, #0x30
    cmp     w11, #9
    b.hi    42f
    cmp     x26, x27
    b.hs    41f
    add     x26, x26, x26, lsl #2
    add     x26, x11, x26, lsl #1
41: add     x19, x19, #1
    b       40b
42: cmp     x25, #0
    cneg    x26, x26, ne
    add     x24, x24, x26               // exp10 = frac_exp + explicit_exp

.Lfb_parsed:
    // Zero mantissa -> ±0.0
    cbz     x22, .Lfb_ret_zero
    // If truncated, append sticky '1' at digs[nd] and decrement exp10
    cbz     x23, 1f
    mov     w10, #1
    strb    w10, [x21, x22]
    add     x22, x22, #1
    sub     x24, x24, #1
1:  // Trim trailing zeros
    cmp     x22, #1
    b.ls    2f
    sub     x10, x22, #1
    ldrb    w11, [x21, x10]
    cbnz    w11, 2f
    mov     x22, x10
    add     x24, x24, #1
    b       1b
2:  // Quick scientific exponent bounds: sci_exp = exp10 + nd - 1
    add     x10, x24, x22
    sub     x10, x10, #1
    cmp     x10, #309
    b.gt    .Lfb_fail                   // > DBL_MAX -> Inf (reject)
    cmn     x10, #325
    b.lt    .Lfb_ret_zero               // < 2^-1075 -> ±0.0

    // Step 2: Build exact big integers N (sp+160) and D (sp+512) on stack
    add     x19, sp, #160               // &N[0]
    bl      .Lbig_zero
    add     x19, sp, #512               // &D[0]
    bl      .Lbig_zero
    mov     x10, #1
    str     x10, [sp, #512]             // D = 1

    // Accumulate digs[0..nd-1] into N in chunks of up to 19 digits
    mov     x25, #0                     // idx into digs
.Lfb_chunk:
    cmp     x25, x22
    b.hs    .Lfb_apply_pow5
    mov     x26, #0                     // chunk_val
    mov     x27, #0                     // chunk_len (1..19)
1:  cmp     x25, x22
    b.hs    2f
    cmp     x27, #19
    b.hs    2f
    ldrb    w10, [x21, x25]
    add     x26, x26, x26, lsl #2
    add     x26, x10, x26, lsl #1
    add     x25, x25, #1
    add     x27, x27, #1
    b       1b
2:  add     x19, sp, #160               // &N
    add     x10, x7, #3, lsl #12        // x7 + 12288
    add     x10, x10, #944              // x7 + 13232 (&pow10_u64[0])
    ldr     x20, [x10, x27, lsl #3]     // 10^chunk_len
    mov     x21, x26                    // chunk_val (addend)
    bl      .Lbig_mul_add
    add     x21, sp, #1216              // restore digs base
    b       .Lfb_chunk

.Lfb_apply_pow5:
    // shift2 = exp10 (saved in [sp + 120])
    str     x24, [sp, #120]
    cmp     x24, #0
    b.eq    .Lfb_find_eb
    b.lt    1f
    // exp10 > 0: N *= 5^exp10
    add     x19, sp, #160
    mov     x25, x24
    bl      .Lbig_mul_pow5
    b       .Lfb_find_eb
1:  // exp10 < 0: D *= 5^(-exp10)
    add     x19, sp, #512
    neg     x25, x24
    bl      .Lbig_mul_pow5

.Lfb_find_eb:
    // Step 3: Exact eb = floor(log2(N/D * 2^shift2))
    add     x19, sp, #160
    bl      .Lbig_bitlen
    mov     x25, x10                    // bn
    add     x19, sp, #512
    bl      .Lbig_bitlen
    mov     x26, x10                    // bd
    ldr     x24, [sp, #120]             // shift2
    sub     x27, x25, x26               // s = bn - bd
    add     x28, x27, x24               // eb_trial = bn - bd + shift2
    // Compare N vs D * 2^s (if s >= 0) or N * 2^(-s) vs D (if s < 0)
    cmp     x27, #0
    b.lt    1f
    // T = D << s, compare N vs T
    add     x19, sp, #864               // dst = T
    add     x20, sp, #512               // src = D
    bl      .Lbig_copy
    add     x19, sp, #864
    mov     x20, x27                    // s
    bl      .Lbig_shl
    add     x19, sp, #160               // N
    add     x20, sp, #864               // T
    bl      .Lbig_cmp
    b       2f
1:  // T = N << (-s), compare T vs D
    add     x19, sp, #864               // dst = T
    add     x20, sp, #160               // src = N
    bl      .Lbig_copy
    add     x19, sp, #864
    neg     x20, x27                    // -s
    bl      .Lbig_shl
    add     x19, sp, #864               // T
    add     x20, sp, #512               // D
    bl      .Lbig_cmp
2:  // If N_aligned < D_aligned (x10 < 0), decrement eb
    cmp     x10, #0
    b.ge    3f
    sub     x28, x28, #1
3:  // Now 2^eb <= val < 2^(eb+1)
    cmp     x28, #1023
    b.gt    .Lfb_fail                   // overflow to Inf
    cmn     x28, #1075
    b.lt    .Lfb_ret_zero               // strictly < 2^-1075 -> ±0.0

    // Step 4: Target ULP exponent exp2 = max(-1074, eb - 52)
    sub     x25, x28, #52               // eb - 52
    mov     x10, #-1074
    cmp     x25, x10
    csel    x25, x10, x25, lt           // x25 = exp2
    str     x25, [sp, #136]             // save exp2
    // Align N/D = val * 2^(-exp2): k = shift2 - exp2
    sub     x26, x24, x25               // k
    cmp     x26, #0
    b.eq    1f
    b.lt    2f
    add     x19, sp, #160               // N <<= k
    mov     x20, x26
    bl      .Lbig_shl
    b       1f
2:  add     x19, sp, #512               // D <<= -k
    neg     x20, x26
    bl      .Lbig_shl
1:  // 53-bit restoring division: q = floor(N / D), N = N % D
    add     x19, sp, #864               // T = D
    add     x20, sp, #512
    bl      .Lbig_copy
    add     x19, sp, #864
    mov     x20, #52
    bl      .Lbig_shl                   // T = D << 52
    mov     x26, #0                     // q = 0
    mov     x27, #(1 << 52)             // bit = 1 << 52
.Lfb_div_loop:
    add     x19, sp, #160               // N
    add     x20, sp, #864               // T
    bl      .Lbig_cmp
    cmp     x10, #0
    b.lt    1f
    add     x19, sp, #160
    add     x20, sp, #864
    bl      .Lbig_sub                   // N -= T
    orr     x26, x26, x27               // q |= bit
1:  add     x19, sp, #864
    bl      .Lbig_shr1                  // T >>= 1
    lsr     x27, x27, #1
    cbnz    x27, .Lfb_div_loop

    // Tie-to-even rounding: compare 2*rem (N << 1) vs D
    add     x19, sp, #160
    mov     x20, #1
    bl      .Lbig_shl                   // N = 2 * rem
    add     x19, sp, #160
    add     x20, sp, #512
    bl      .Lbig_cmp                   // cmp(2*rem, D)
    cmp     x10, #0
    b.lt    .Lfb_pack
    b.gt    1f
    // Exact tie: round up iff q is odd
    tbz     x26, #0, .Lfb_pack
1:  add     x26, x26, #1

.Lfb_pack:
    ldr     x25, [sp, #136]             // exp2
    ldr     x20, [sp, #112]             // neg
    lsl     x20, x20, #63               // sign bit
    // Check carry into bit 53
    tbnz    x26, #53, 1f
    // Subnormal if exp2 == -1074 && q < 2^52
    mov     x10, #-1074
    cmp     x25, x10
    b.ne    2f
    tbnz    x26, #52, 2f                // rounded up to smallest normal!
    orr     x14, x20, x26               // subnormal: biased_exp = 0, frac = q
    b       .Lfb_emit
1:  mov     x26, #(1 << 52)
    add     x25, x25, #1
2:  add     x25, x25, #1075             // biased_exp = exp2 + 1023 + 52
    cmp     x25, #2046
    b.gt    .Lfb_fail                   // overflow to Inf -> reject
    bic     x14, x26, #(1 << 52)
    bfi     x14, x25, #52, #11
    orr     x14, x14, x20
.Lfb_emit:
    movz    x10, #0x6400, lsl #48       // 'd' << 56
    stp     x10, x14, [x4], #16
.Lfb_ret:
    ldp     x9,  x13, [sp, #0]
    ldp     x19, x20, [sp, #16]
    ldp     x21, x22, [sp, #32]
    ldp     x23, x24, [sp, #48]
    ldp     x25, x26, [sp, #64]
    ldp     x27, x28, [sp, #80]
    ldp     x29, x30, [sp, #96]
    add     sp, sp, #2048
    ret
.Lfb_ret_zero:
    ldr     x14, [sp, #112]
    lsl     x14, x14, #63
    b       .Lfb_emit
.Lfb_fail:
    ldp     x9,  x13, [sp, #0]
    ldp     x19, x20, [sp, #16]
    ldp     x21, x22, [sp, #32]
    ldp     x23, x24, [sp, #48]
    ldp     x25, x26, [sp, #64]
    ldp     x27, x28, [sp, #80]
    ldp     x29, x30, [sp, #96]
    add     sp, sp, #2048
    b       .Lfail

// ---- 44-word (2816-bit) big-integer helpers for .Lfloat_exact_fallback
.Lbig_zero:                             // x19 = buf
    mov     x10, #22
    mov     x11, x19
1:  stp     xzr, xzr, [x11], #16
    subs    x10, x10, #1
    b.ne    1b
    ret

.Lbig_copy:                             // x19 = dst, x20 = src
    mov     x10, #22
    mov     x14, x19
    mov     x15, x20
1:  ldp     x11, x12, [x15], #16
    stp     x11, x12, [x14], #16
    subs    x10, x10, #1
    b.ne    1b
    ret

.Lbig_mul_add:                          // x19 = buf, x20 = mult, x21 = carry_in
    mov     x10, #0
1:  ldr     x11, [x19, x10, lsl #3]
    mul     x12, x11, x20
    umulh   x14, x11, x20
    adds    x12, x12, x21
    adc     x21, x14, xzr
    str     x12, [x19, x10, lsl #3]
    add     x10, x10, #1
    cmp     x10, #44
    b.lo    1b
    ret

.Lbig_mul_pow5:                         // x19 = buf, x25 = power >= 0 (clobbers x20, x21, x25, x26)
    mov     x26, x30                    // save lr (leaf-to-leaf call to .Lbig_mul_add)
1:  cmp     x25, #27
    b.lo    2f
    movz    x20, #0x079d                // 5^27 = 0x6765c793fa10079d
    movk    x20, #0xfa10, lsl #16
    movk    x20, #0xc793, lsl #32
    movk    x20, #0x6765, lsl #48
    mov     x21, #0
    bl      .Lbig_mul_add
    sub     x25, x25, #27
    b       1b
2:  cbz     x25, 4f
    mov     x20, #1
3:  add     x20, x20, x20, lsl #2       // *5
    subs    x25, x25, #1
    b.ne    3b
    mov     x21, #0
    bl      .Lbig_mul_add
4:  mov     x30, x26
    ret

.Lbig_bitlen:                           // x19 = buf -> x10 = bitlen
    mov     x10, #43
1:  ldr     x11, [x19, x10, lsl #3]
    cbnz    x11, 2f
    subs    x10, x10, #1
    b.ge    1b
    mov     x10, #0
    ret
2:  clz     x11, x11
    lsl     x10, x10, #6
    add     x10, x10, #64
    sub     x10, x10, x11
    ret

.Lbig_shl:                              // x19 = buf, x20 = bits >= 0
    lsr     x10, x20, #6                // ws = word shift
    and     x11, x20, #63               // bs = bit shift
    cbz     x10, 2f
    mov     x12, #43
1:  subs    x14, x12, x10
    b.lt    11f
    ldr     x15, [x19, x14, lsl #3]
    b       12f
11: mov     x15, #0
12: str     x15, [x19, x12, lsl #3]
    subs    x12, x12, #1
    b.ge    1b
2:  cbz     x11, 4f
    mov     x10, #64
    sub     x10, x10, x11               // rbs = 64 - bs
    mov     x12, #43
3:  ldr     x14, [x19, x12, lsl #3]
    sub     x15, x12, #1
    ldr     x15, [x19, x15, lsl #3]
    lsl     x14, x14, x11
    lsr     x15, x15, x10
    orr     x14, x14, x15
    str     x14, [x19, x12, lsl #3]
    subs    x12, x12, #1
    b.ne    3b
    ldr     x14, [x19]
    lsl     x14, x14, x11
    str     x14, [x19]
4:  ret

.Lbig_shr1:                             // x19 = buf
    mov     x10, #0
1:  add     x11, x19, x10, lsl #3
    ldp     x12, x14, [x11]
    extr    x12, x14, x12, #1
    str     x12, [x11]
    add     x10, x10, #1
    cmp     x10, #43
    b.lo    1b
    ldr     x12, [x19, #344]
    lsr     x12, x12, #1
    str     x12, [x19, #344]
    ret

.Lbig_cmp:                              // x19 = a, x20 = b -> x10 = -1, 0, +1
    mov     x11, #43
1:  ldr     x12, [x19, x11, lsl #3]
    ldr     x14, [x20, x11, lsl #3]
    cmp     x12, x14
    b.ne    2f
    subs    x11, x11, #1
    b.ge    1b
    mov     x10, #0
    ret
2:  cset    x10, hi
    csinv   x10, x10, xzr, hi           // +1 if hi, -1 if lo
    ret

.Lbig_sub:                              // x19 = a, x20 = b (a -= b, requires a >= b)
    mov     x10, #44
    mov     x11, x19
    mov     x12, x20
    subs    xzr, xzr, xzr               // C = 1 (no borrow)
1:  ldr     x14, [x11]
    ldr     x15, [x12], #8
    sbcs    x14, x14, x15
    str     x14, [x11], #8
    sub     x10, x10, #1
    cbnz    x10, 1b
    ret
