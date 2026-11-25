#!/usr/bin/env python3
"""asm/exp2/k2.S = k1.S + token fusion and a short float path.

  * '-' gets its own value class, so unsigned numbers carry no sign logic
  * a number or literal directly followed by ',' consumes the comma's index too
  * numbers of the form  d{1,7} '.' d{1,15} <terminator>  are validated inline with one 16-byte
    digit mask (they are kept as text), instead of going to the 32-byte slow path
"""
import os
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
s = open(os.path.join(ROOT, "asm", "exp2", "k1.S")).read()

def sub1(old, new, count=1):
    global s
    assert s.count(old) == count, (old[:60], s.count(old))
    s = s.replace(old, new)

s = s.replace("simdjson_stage2_k1", "simdjson_stage2_k2").replace("experiment k1", "experiment k2")

# --- NUMBER macro
i = s.index("// Number starting at w9 with first byte w10; branches to \\cont.")
j = s.index(".macro LIT4 lo, hi, tag, cont")
NUMBER = r'''// Number at w9 (\neg = 1: the byte at w9 is '-'). Ends at \cont, or at \cont_comma having also
// consumed the index of a directly following ','.
.macro NUMBER neg, cont, cont_comma
    add     x12, x0, x9
  .if \neg
    add     x12, x12, #1
  .endif
    ldr     x13, [x12]
    eor     x14, x13, x21
    add     x15, x14, x22
    orr     x15, x15, x14
    and     x15, x15, x23
    rbit    x15, x15
    clz     x15, x15                    // 8 * digits + (4..7)
    and     x10, x15, #0x78             // 8 * digits
    sub     w11, w10, #8
    cmp     w11, #48
    b.hi    8f                          // 0 digits, or 8 and more
    lsr     x11, x13, x10
    and     x11, x11, #0xff             // the byte after the digits
    tst     x14, #0xff
    b.eq    7f                          // leading '0'
6:  neg     x10, x10
    lsl     x14, x14, x10
    SWAR8   x14, x10
  .if \neg
    neg     x14, x14
  .endif
    cmp     w11, #0x2c
    b.ne    5f
    stp     x20, x14, [x4], #16
    add     x2, x2, #4
    b       \cont_comma
5:  cmp     w11, #0x2e
    b.eq    4f
    ldrb    w11, [x25, x11]
    cbz     w11, 8f
    stp     x20, x14, [x4], #16
    b       \cont
4:  // digits '.' ...: one 16-byte digit mask for the fraction
    and     x10, x15, #0x78
    add     x12, x12, x10, lsr #3       // the '.'
    ldur    q0, [x12, #1]
    sub     v0.16b, v0.16b, v16.16b
    cmhi    v0.16b, v17.16b, v0.16b
    shrn    v0.8b, v0.8h, #4
    fmov    x13, d0
    mvn     x13, x13
    rbit    x13, x13
    clz     x13, x13
    lsr     x13, x13, #2                // fraction digits (16: more follow)
    sub     w11, w13, #1
    cmp     w11, #15
    b.hs    8f
    add     x12, x12, x13
    ldrb    w11, [x12, #1]              // the byte after the fraction
    sub     x13, x12, x0
    sub     x13, x13, x9
    add     x13, x13, #1                // length of the number text
    movz    x10, #0x6400, lsl #48
    orr     x10, x10, x9
    cmp     w11, #0x2c
    b.ne    3f
    stp     x10, x13, [x4], #16
    add     x2, x2, #4
    b       \cont_comma
3:  ldrb    w11, [x25, x11]
    cbz     w11, 8f
    stp     x10, x13, [x4], #16
    b       \cont
7:  cmp     x10, #8                     // leading '0': "0", "0.xxx" and "-0.xxx" continue here
    b.ne    8f
  .if \neg
    cmp     w11, #0x2e
    b.eq    6b
  .else
    b       6b
  .endif
8:  mov     w11, #\neg
    bl      .Lnumber_slow
    b       \cont
.endm

'''
s = s[:i] + NUMBER + s[j:]

# --- literals: fuse a directly following comma
i = s.index(".macro LIT4 lo, hi, tag, cont")
j = s.index("// Four hex digits at")
LIT = r'''.macro LIT4 lo, hi, tag, cont, cont_comma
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
    add     x2, x2, #4
    b       \cont_comma
1:  ldrb    w14, [x25, x15]
    cbz     w14, .Lfail
    b       \cont
.endm

.macro LIT_FALSE cont, cont_comma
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
    add     x2, x2, #4
    b       \cont_comma
1:  ldrb    w14, [x25, x15]
    cbz     w14, .Lfail
    b       \cont
.endm

'''
s = s[:i] + LIT + s[j:]

# --- frame: two 16-slot jump tables
sub1("    sub     sp, sp, #256\n    stp     x19, x20, [sp, #128]\n    stp     x21, x22, [sp, #144]\n"
     "    stp     x23, x24, [sp, #160]\n    stp     x25, x26, [sp, #176]\n    stp     x27, x28, [sp, #192]\n"
     "    str     x30, [sp, #208]\n",
     "    sub     sp, sp, #368\n    stp     x19, x20, [sp, #256]\n    stp     x21, x22, [sp, #272]\n"
     "    stp     x23, x24, [sp, #288]\n    stp     x25, x26, [sp, #304]\n    stp     x27, x28, [sp, #320]\n"
     "    str     x30, [sp, #336]\n")
sub1("    ldp     x19, x20, [sp, #128]\n    ldp     x21, x22, [sp, #144]\n    ldp     x23, x24, [sp, #160]\n"
     "    ldp     x25, x26, [sp, #176]\n    ldp     x27, x28, [sp, #192]\n    ldr     x30, [sp, #208]\n"
     "    add     sp, sp, #256\n",
     "    ldp     x19, x20, [sp, #256]\n    ldp     x21, x22, [sp, #272]\n    ldp     x23, x24, [sp, #288]\n"
     "    ldp     x25, x26, [sp, #304]\n    ldp     x27, x28, [sp, #320]\n    ldr     x30, [sp, #336]\n"
     "    add     sp, sp, #368\n")
sub1("    add     x24, sp, #64\n", "    add     x24, sp, #128\n")
i = s.index("    // jump tables, indexed by value class")
j = s.index("    NEXT\n    cmp     w10, #0x5b\n    b.eq    .Lr_lb\n")
JT = '''    // jump tables, indexed by value class:
    //   0 bad, 1 digit, 2 string, 3 t, 4 f, 5 n, 6 [, 7 {, 8 '-'
    adr     x9, .Lfail
    adr     x10, .La_num
    stp     x9, x10, [sp]
    adr     x10, .Lo_num
    stp     x9, x10, [sp, #128]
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
    adr     x9, .La_neg
    str     x9, [sp, #64]
    adr     x9, .Lo_neg
    str     x9, [sp, #192]

'''
s = s[:i] + JT + s[j:]

# --- handlers
sub1('''.La_num:
    NUMBER  .Larray_continue
.La_true:
    LIT4    0x7274, 0x6575, 0x7400, .Larray_continue
.La_null:
    LIT4    0x756e, 0x6c6c, 0x6e00, .Larray_continue
.La_false:
    LIT_FALSE .Larray_continue
''', '''.La_num:
    NUMBER  0, .Larray_continue, .Larray_value
.La_neg:
    NUMBER  1, .Larray_continue, .Larray_value
.La_true:
    LIT4    0x7274, 0x6575, 0x7400, .Larray_continue, .Larray_value
.La_null:
    LIT4    0x756e, 0x6c6c, 0x6e00, .Larray_continue, .Larray_value
.La_false:
    LIT_FALSE .Larray_continue, .Larray_value
''')
sub1('''    cmp     w10, #0x2c
    b.ne    .Larr_not_comma
    NEXT
    DISPATCH_ARR
''', '''    cmp     w10, #0x2c
    b.ne    .Larr_not_comma
.Larray_value:
    NEXT
    DISPATCH_ARR
''')
sub1('''.Lo_num:
    NUMBER  .Lobject_continue
.Lo_true:
    LIT4    0x7274, 0x6575, 0x7400, .Lobject_continue
.Lo_null:
    LIT4    0x756e, 0x6c6c, 0x6e00, .Lobject_continue
.Lo_false:
    LIT_FALSE .Lobject_continue
''', '''.Lo_num:
    NUMBER  0, .Lobject_continue, .Lobject_key
.Lo_neg:
    NUMBER  1, .Lobject_continue, .Lobject_key
.Lo_true:
    LIT4    0x7274, 0x6575, 0x7400, .Lobject_continue, .Lobject_key
.Lo_null:
    LIT4    0x756e, 0x6c6c, 0x6e00, .Lobject_continue, .Lobject_key
.Lo_false:
    LIT_FALSE .Lobject_continue, .Lobject_key
''')
sub1('''    cmp     w10, #0x2c
    b.ne    .Lobj_not_comma
    NEXT
    cmp     w10, #0x22
''', '''    cmp     w10, #0x2c
    b.ne    .Lobj_not_comma
.Lobject_key:
    NEXT
    cmp     w10, #0x22
''')
# number_slow recomputes the digit pointer from w9 and the sign flag
sub1('''.Lnumber_slow:
    ldp     q0, q1, [x12]
''', '''.Lnumber_slow:
    add     x12, x0, x9
    add     x12, x12, x11
    ldp     q0, q1, [x12]
''')
open(os.path.join(ROOT, "asm", "exp2", "k2.S"), "w").write(
    "// GENERATED by scripts/exp2/gen_k2.py from asm/exp2/k1.S -- do not edit.\n" + s)
print("wrote asm/exp2/k2.S")
