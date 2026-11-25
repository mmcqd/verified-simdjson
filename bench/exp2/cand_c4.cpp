// c4: c3 with the 8-byte SWAR path tried first for short integers (1..7 digits + terminator in
// one 8-byte load), and the 32-byte NEON scan only for everything else.
// c3: c2 + branch-free number scanning. One 32-byte NEON digit mask per number gives every digit
// run by bit tricks: integers up to 16 digits are parsed with SWAR, and non-integer numbers
// (kept as text) are syntax-checked without a per-byte loop.
// (c2: tuned single-pass state machine, C++ prototype of the asm design.)
//   * O(1) strings from closing-quote indices (as c1); 16-byte-at-a-time unescape for the rest
//   * threaded dispatch: one jump table per grammar position, indexed by a byte class
//   * SWAR fast path for integers of up to 7 digits; everything else takes the generic parser
//   * no per-token bounds check: the index array ends in sentinels, only `[` can loop on them
#include "s2_scalar.h"
#include <initializer_list>

namespace {
struct Frame { uint32_t open; uint32_t kind; };

enum Cls : uint8_t { C_BAD, C_NUM, C_STR, C_T, C_F, C_N, C_LB, C_LC, C_RB, C_RC, C_COLON, C_COMMA, C_COUNT };

struct Tables {
  uint8_t cls[256];
  uint8_t term[256];
  Tables() {
    for (int i = 0; i < 256; i++) { cls[i] = C_BAD; term[i] = 0; }
    for (int c = '0'; c <= '9'; c++) cls[c] = C_NUM;
    cls['-'] = C_NUM; cls['"'] = C_STR; cls['t'] = C_T; cls['f'] = C_F; cls['n'] = C_N;
    cls['['] = C_LB; cls['{'] = C_LC; cls[']'] = C_RB; cls['}'] = C_RC; cls[':'] = C_COLON; cls[','] = C_COMMA;
    for (int c : {0x20, 0x09, 0x0a, 0x0d, 0x2c, 0x5d, 0x7d}) term[c] = 1;
  }
};
const Tables T;

inline bool has_bs(const uint64_t *m, uint32_t a, uint32_t b) {
  uint32_t wa = a >> 6, wb = b >> 6;
  uint64_t lo = ~0ull << (a & 63), hi = ~(~0ull << (b & 63));
  if (wa == wb) return (m[wa] & lo & hi) != 0;
  if (m[wa] & lo) return true;
  for (uint32_t w = wa + 1; w < wb; w++) if (m[w]) return true;
  return (m[wb] & hi) != 0;
}

// Decode a string that contains a backslash: copy 16 bytes at a time up to each backslash.
__attribute__((noinline)) int64_t unescape16(const uint8_t *p, const uint8_t *end, uint8_t *out) {
  uint8_t *o = out;
  const uint8x16_t bs = vdupq_n_u8('\\');
  while (p < end) {
    uint8x16_t v = vld1q_u8(p);
    vst1q_u8(o, v);
    uint64_t bits = vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(vceqq_u8(v, bs)), 4)), 0);
    size_t room = (size_t)(end - p);
    size_t k = bits ? (size_t)(__builtin_ctzll(bits) >> 2) : 16;
    if (k >= room) { o += room; break; }
    if (k == 16) { p += 16; o += 16; continue; }
    p += k; o += k;
    uint8_t x = p[1];
    switch (x) {
      case '"': *o++ = '"'; p += 2; break;
      case '\\': *o++ = '\\'; p += 2; break;
      case '/': *o++ = '/'; p += 2; break;
      case 'b': *o++ = 8; p += 2; break;
      case 'f': *o++ = 12; p += 2; break;
      case 'n': *o++ = 10; p += 2; break;
      case 'r': *o++ = 13; p += 2; break;
      case 't': *o++ = 9; p += 2; break;
      case 'u': {
        int u = s2_hex4(p + 2);
        if (u < 0) return -1;
        p += 6;
        if (u >= 0xD800 && u < 0xDC00) {
          if (p[0] != '\\' || p[1] != 'u') return -1;
          int lo = s2_hex4(p + 2);
          if (lo < 0xDC00 || lo >= 0xE000) return -1;
          p += 6;
          o += s2_utf8(0x10000 + ((uint32_t)(u - 0xD800) << 10) + (uint32_t)(lo - 0xDC00), o);
        } else if (u >= 0xDC00 && u < 0xE000) return -1;
        else o += s2_utf8((uint32_t)u, o);
        break;
      }
      default: return -1;
    }
    if (p > end) return -1;   // an escape ran past the closing quote
  }
  return o - out;
}

__attribute__((noinline)) bool string_escaped(const uint8_t *buf, uint32_t pos, uint32_t close, uint64_t *tape,
                                              uint8_t *strbuf, size_t *sb) {
  int64_t n = unescape16(buf + pos + 1, buf + close, strbuf + *sb);
  if (n < 0 || n >= (1 << 24)) return false;
  *tape = S2_TAG('e') | ((uint64_t)n << 32) | (uint64_t)*sb;
  *sb += (size_t)n;
  return true;
}

inline uint64_t swar8(uint64_t x) {          // 8 ASCII-digit bytes (already ^ '0'), first digit in the low byte
  x = (x * 2561) >> 8;
  x = ((x & 0x00ff00ff00ff00ffull) * 6553601) >> 16;
  return ((x & 0x0000ffff0000ffffull) * 42949672960001ull) >> 32;
}

// Number at buf[pos] (first byte `c`). Writes 2 tape words; false on a syntax error.
inline __attribute__((always_inline)) bool number_fast(const uint8_t *buf, uint32_t pos, uint8_t c, uint64_t *tape) {
  uint64_t neg = (c == '-');
  const uint8_t *p = buf + pos + neg;
  {
    uint64_t w;
    memcpy(&w, p, 8);
    uint64_t x = w ^ 0x3030303030303030ull;
    uint64_t nd8 = ((x + 0x0606060606060606ull) | x) & 0xf0f0f0f0f0f0f0f0ull;
    unsigned nd = (unsigned)__builtin_ctzll(nd8 | (1ull << 63)) >> 3;
    uint8_t tc = (uint8_t)(w >> (8 * nd));
    bool zero_first = (uint8_t)w == '0';
    if (__builtin_expect((nd - 1u < 7u) & T.term[tc] & !(zero_first & ((nd > 1) | (neg != 0))), 1)) {
      uint64_t v = swar8(x << (64 - 8 * nd));
      tape[0] = S2_TAG('l');
      tape[1] = neg ? 0 - v : v;
      return true;
    }
  }
  const uint8x16_t z = vdupq_n_u8('0'), ten = vdupq_n_u8(10);
  const uint8x16_t bit = vreinterpretq_u8_u64(vdupq_n_u64(0x8040201008040201ull));
  uint8x16_t v0 = vld1q_u8(p), v1 = vld1q_u8(p + 16);
  uint8x16_t d0 = vandq_u8(vcltq_u8(vsubq_u8(v0, z), ten), bit);
  uint8x16_t d1 = vandq_u8(vcltq_u8(vsubq_u8(v1, z), ten), bit);
  uint8x16_t s = vpaddq_u8(d0, d1);
  s = vpaddq_u8(s, s);
  s = vpaddq_u8(s, s);
  uint64_t nond = ~(uint64_t)vgetq_lane_u32(vreinterpretq_u32_u8(s), 0);   // bit k set: p[k] is not a digit (bits >= 32 set)
  unsigned k1 = (unsigned)__builtin_ctzll(nond);                           // length of the integer part
  if (__builtin_expect(k1 >= 32, 0)) return s2_number(buf, pos, tape);     // digits run past the window
  uint8_t c1 = p[k1];
  uint8_t first = p[0];
  if (__builtin_expect((k1 == 0) | ((first == '0') & (k1 > 1)), 0)) return false;
  if (__builtin_expect(T.term[c1], 1)) {
    if (__builtin_expect((k1 <= 16) & !(neg & (first == '0')), 1)) {
      uint64_t lo;
      memcpy(&lo, p, 8);
      lo ^= 0x3030303030303030ull;
      uint64_t v;
      if (k1 <= 8) v = swar8(lo << (64 - 8 * k1));
      else {
        // the first k1-8 digits are the high part, the last 8 digits (an unaligned load) the low part
        uint64_t last8;
        memcpy(&last8, p + k1 - 8, 8);
        v = swar8(lo << (64 - 8 * (k1 - 8))) * 100000000ull + swar8(last8 ^ 0x3030303030303030ull);
      }
      tape[0] = S2_TAG('l');
      tape[1] = neg ? 0 - v : v;
      return true;
    }
    return s2_number(buf, pos, tape);            // 17+ digits or "-0"
  }
  unsigned q = k1;
  uint8_t ch = c1;
  if (ch == '.') {
    unsigned kf = (unsigned)__builtin_ctzll(nond >> (q + 1));
    if (__builtin_expect(kf == 0, 0)) return q + 1 >= 32 ? s2_number(buf, pos, tape) : false;
    q += 1 + kf;
    if (__builtin_expect(q >= 32, 0)) return s2_number(buf, pos, tape);
    ch = p[q];
  }
  if ((ch | 0x20) == 'e') {
    q++;
    q += (p[q] == '+') | (p[q] == '-');
    if (__builtin_expect(q >= 32, 0)) return s2_number(buf, pos, tape);
    unsigned ke = (unsigned)__builtin_ctzll(nond >> q);
    if (__builtin_expect(ke == 0, 0)) return false;
    q += ke;
    if (__builtin_expect(q >= 32, 0)) return s2_number(buf, pos, tape);
    ch = p[q];
  }
  if (__builtin_expect(!T.term[ch], 0)) return false;
  tape[0] = S2_TAG('d') | pos;
  tape[1] = neg + q;
  return true;
}
}  // namespace

int64_t s2_c4(const uint8_t *buf, size_t len, const uint32_t *idx_unused, size_t n_unused, uint64_t *tape,
              uint8_t *strbuf, const S1Ext *ext) {
  (void)idx_unused; (void)n_unused;
  if (ext->ctrl_in_string) return S2_ERR_SYNTAX;
  const uint32_t *idx = ext->idxq;
  const size_t n = ext->n_idxq;
  const uint64_t *bsm = ext->bsmask;
  const bool any_bs = ext->any_backslash;
  Frame stack[S2_MAX_DEPTH + 1];
  size_t depth = 0, i = 0, t = 1, sb = 0;
  uint32_t pos;
  uint8_t c;

  static const void *const ARR_VALUE[C_COUNT] = {&&fail, &&a_num, &&a_str, &&a_true, &&a_false, &&a_null,
                                                 &&array_begin, &&object_begin, &&fail, &&fail, &&fail, &&fail};
  static const void *const OBJ_VALUE[C_COUNT] = {&&fail, &&o_num, &&o_str, &&o_true, &&o_false, &&o_null,
                                                 &&array_begin, &&object_begin, &&fail, &&fail, &&fail, &&fail};

#define NEXT() do { pos = idx[i++]; c = buf[pos]; } while (0)
#define STRING()                                                                          \
  do {                                                                                    \
    uint32_t close = idx[i++];                                                            \
    uint64_t slen = (uint64_t)close - pos - 1;                                            \
    if (__builtin_expect(slen >= (1u << 24), 0)) goto fail;                               \
    if (__builtin_expect(any_bs && has_bs(bsm, pos, close), 0)) {                         \
      if (!string_escaped(buf, pos, close, &tape[t], strbuf, &sb)) goto fail;             \
    } else tape[t] = S2_TAG('"') | (slen << 32) | (pos + 1);                              \
    t++;                                                                                  \
  } while (0)
#define NUMBER() do { if (__builtin_expect(!number_fast(buf, pos, c, &tape[t]), 0)) goto fail; t += 2; } while (0)
#define LIT4(word, tag)                                                                   \
  do {                                                                                    \
    uint64_t w;                                                                           \
    memcpy(&w, buf + pos, 8);                                                             \
    if (__builtin_expect(((uint32_t)w != (word)) | !T.term[(uint8_t)(w >> 32)], 0)) goto fail; \
    tape[t++] = S2_TAG(tag);                                                              \
  } while (0)
#define LIT5()                                                                            \
  do {                                                                                    \
    uint64_t w;                                                                           \
    memcpy(&w, buf + pos, 8);                                                             \
    if (__builtin_expect(((w & 0xffffffffffull) != 0x65736c6166ull) | !T.term[(uint8_t)(w >> 40)], 0)) goto fail; \
    tape[t++] = S2_TAG('f');                                                              \
  } while (0)
#define OPEN(k)                                                                           \
  do {                                                                                    \
    if (__builtin_expect((depth == S2_MAX_DEPTH) | (i > n), 0)) goto fail_depth;          \
    stack[depth].open = (uint32_t)t; stack[depth].kind = (k); depth++; t++;               \
  } while (0)
#define CLOSE(opentag, closetag)                                                          \
  do {                                                                                    \
    depth--;                                                                              \
    uint32_t o = stack[depth].open;                                                       \
    tape[o] = S2_TAG(opentag) | t;                                                        \
    tape[t] = S2_TAG(closetag) | o; t++;                                                  \
  } while (0)

  if (n == 0) return S2_ERR_SYNTAX;
  NEXT();
  if (c == '{') goto object_begin;
  if (c == '[') goto array_begin;
  {
    // Root scalar (rare): parse a space-padded copy with the generic routines.
    if (c == '"') { if (n != 2) return S2_ERR_SYNTAX; STRING(); goto document_end; }
    if (n != 1) return S2_ERR_SYNTAX;
    size_t l = len - pos;
    if (l > 4096) return S2_ERR_UNSUPPORTED;
    uint8_t tmp[4096 + 64];
    memcpy(tmp, buf + pos, l);
    memset(tmp + l, ' ', 64);
    uint64_t w[2];
    if (c == 't' || c == 'f' || c == 'n') { if (!s2_literal(tmp, 0, w)) return S2_ERR_SYNTAX; tape[t++] = w[0]; }
    else {
      if (!s2_number(tmp, 0, w)) return S2_ERR_SYNTAX;
      if ((w[0] >> 56) == 'd') w[0] = S2_TAG('d') | pos;
      tape[t++] = w[0]; tape[t++] = w[1];
    }
    goto document_end;
  }

  // ---------------------------------------------------------------- objects
object_begin:
  OPEN(1);
  NEXT();
  if (c == '}') { CLOSE('{', '}'); goto scope_end; }
  if (c != '"') goto fail;
object_field:
  STRING();                       // key
  NEXT();
  if (c != ':') goto fail;
  NEXT();
  goto *OBJ_VALUE[T.cls[c]];
o_str:   STRING(); goto object_continue;
o_num:   NUMBER(); goto object_continue;
o_true:  LIT4(0x65757274u, 't'); goto object_continue;
o_null:  LIT4(0x6c6c756eu, 'n'); goto object_continue;
o_false: LIT5(); goto object_continue;
object_continue:
  NEXT();
  if (c == ',') { NEXT(); if (c != '"') goto fail; goto object_field; }
  if (c == '}') { CLOSE('{', '}'); goto scope_end; }
  goto fail;

  // ---------------------------------------------------------------- arrays
array_begin:
  OPEN(0);
  NEXT();
  if (c == ']') { CLOSE('[', ']'); goto scope_end; }
  goto *ARR_VALUE[T.cls[c]];
a_str:   STRING(); goto array_continue;
a_num:   NUMBER(); goto array_continue;
a_true:  LIT4(0x65757274u, 't'); goto array_continue;
a_null:  LIT4(0x6c6c756eu, 'n'); goto array_continue;
a_false: LIT5(); goto array_continue;
array_continue:
  NEXT();
  if (c == ',') { NEXT(); goto *ARR_VALUE[T.cls[c]]; }
  if (c == ']') { CLOSE('[', ']'); goto scope_end; }
  goto fail;

scope_end:
  if (depth == 0) goto document_end;
  if (stack[depth - 1].kind == 0) goto array_continue;
  goto object_continue;

document_end:
  if (i != n) return S2_ERR_SYNTAX;
  tape[0] = S2_TAG('r') | t;
  tape[t++] = S2_TAG('r');
  return (int64_t)t;
fail:
  return S2_ERR_SYNTAX;
fail_depth:
  return i > n ? S2_ERR_SYNTAX : S2_ERR_DEPTH;
}
