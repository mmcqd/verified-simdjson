// Stage 2 speed lab: straightforward scalar parsers shared by the baseline candidates.
#pragma once
#include "s2.h"
#include <arm_neon.h>
#include <cstring>

static inline bool s2_is_ws(uint8_t c) { return c == 0x20 || c == 0x09 || c == 0x0a || c == 0x0d; }
// What may directly follow a number or literal inside a container.
static inline bool s2_scalar_end(uint8_t c) { return s2_is_ws(c) || c == ',' || c == ']' || c == '}'; }
static inline bool s2_digit(uint8_t c) { return (uint8_t)(c - '0') <= 9; }

// Number at buf[pos]: writes 2 tape words. Returns false on a syntax error.
static inline bool s2_number(const uint8_t *buf, uint32_t pos, uint64_t *tape) {
  const uint8_t *start = buf + pos, *p = start;
  bool neg = (*p == '-');
  p += neg;
  const uint8_t *ds = p;
  unsigned __int128 v = 0;
  while (s2_digit(*p)) { if (p - ds < 21) v = v * 10 + (*p - '0'); p++; }
  size_t nd = p - ds;
  if (nd == 0) return false;
  if (ds[0] == '0' && nd > 1) return false;
  bool is_int = true;
  if (*p == '.') {
    is_int = false; p++;
    const uint8_t *fs = p;
    while (s2_digit(*p)) p++;
    if (p == fs) return false;
  }
  if (*p == 'e' || *p == 'E') {
    is_int = false; p++;
    if (*p == '+' || *p == '-') p++;
    const uint8_t *es = p;
    while (s2_digit(*p)) p++;
    if (p == es) return false;
  }
  if (!s2_scalar_end(*p)) return false;
  if (is_int && nd <= 20) {
    if (!neg) {
      if (v <= (unsigned __int128)INT64_MAX) { tape[0] = S2_TAG('l'); tape[1] = (uint64_t)v; return true; }
      if (v <= (unsigned __int128)UINT64_MAX) { tape[0] = S2_TAG('u'); tape[1] = (uint64_t)v; return true; }
    } else if (v != 0 && v <= ((unsigned __int128)1 << 63)) {   // "-0" stays textual: it is not the integer 0
      tape[0] = S2_TAG('l'); tape[1] = (uint64_t)(0 - (uint64_t)v); return true;
    }
  }
  tape[0] = S2_TAG('d') | pos;
  tape[1] = (uint64_t)(p - start);
  return true;
}

static inline bool s2_literal(const uint8_t *buf, uint32_t pos, uint64_t *tape) {
  const uint8_t *p = buf + pos;
  if (memcmp(p, "true", 4) == 0 && s2_scalar_end(p[4])) { *tape = S2_TAG('t'); return true; }
  if (memcmp(p, "false", 5) == 0 && s2_scalar_end(p[5])) { *tape = S2_TAG('f'); return true; }
  if (memcmp(p, "null", 4) == 0 && s2_scalar_end(p[4])) { *tape = S2_TAG('n'); return true; }
  return false;
}

static inline int s2_hex(uint8_t c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}
static inline int s2_hex4(const uint8_t *p) {
  int a = s2_hex(p[0]), b = s2_hex(p[1]), c = s2_hex(p[2]), d = s2_hex(p[3]);
  if ((a | b | c | d) < 0) return -1;
  return (a << 12) | (b << 8) | (c << 4) | d;
}
static inline size_t s2_utf8(uint32_t cp, uint8_t *o) {
  if (cp < 0x80) { o[0] = cp; return 1; }
  if (cp < 0x800) { o[0] = 0xC0 | (cp >> 6); o[1] = 0x80 | (cp & 0x3f); return 2; }
  if (cp < 0x10000) { o[0] = 0xE0 | (cp >> 12); o[1] = 0x80 | ((cp >> 6) & 0x3f); o[2] = 0x80 | (cp & 0x3f); return 3; }
  o[0] = 0xF0 | (cp >> 18); o[1] = 0x80 | ((cp >> 12) & 0x3f); o[2] = 0x80 | ((cp >> 6) & 0x3f); o[3] = 0x80 | (cp & 0x3f);
  return 4;
}

// Decode the string content starting at `p` (just after the opening quote, or anywhere inside)
// into `out`, up to the closing quote. Returns the number of bytes written, or -1 on error.
static inline int64_t s2_unescape(const uint8_t *p, uint8_t *out) {
  uint8_t *o = out;
  for (;;) {
    uint8_t c = *p;
    if (c == '"') return o - out;
    if (c < 0x20) return -1;
    if (c != '\\') { *o++ = c; p++; continue; }
    uint8_t x = p[1];
    switch (x) {
      case '"': *o++ = '"'; p += 2; continue;
      case '\\': *o++ = '\\'; p += 2; continue;
      case '/': *o++ = '/'; p += 2; continue;
      case 'b': *o++ = 8; p += 2; continue;
      case 'f': *o++ = 12; p += 2; continue;
      case 'n': *o++ = 10; p += 2; continue;
      case 'r': *o++ = 13; p += 2; continue;
      case 't': *o++ = 9; p += 2; continue;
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
        } else if (u >= 0xDC00 && u < 0xE000) {
          return -1;
        } else {
          o += s2_utf8((uint32_t)u, o);
        }
        continue;
      }
      default: return -1;
    }
  }
}

// String whose opening quote is at buf[pos]: writes 1 tape word; escaped strings are decoded
// into strbuf at *sb. Scans for the closing quote (Stage 1 guarantees it exists).
static inline bool s2_string_scan(const uint8_t *buf, uint32_t pos, uint64_t *tape, uint8_t *strbuf, size_t *sb) {
  const uint8_t *s = buf + pos + 1, *p = s;
  const uint8x16_t q = vdupq_n_u8('"'), bs = vdupq_n_u8('\\'), ctl = vdupq_n_u8(0x20);
  for (;;) {
    uint8x16_t v = vld1q_u8(p);
    uint8x16_t m = vorrq_u8(vorrq_u8(vceqq_u8(v, q), vceqq_u8(v, bs)), vcltq_u8(v, ctl));
    uint64_t bits = vget_lane_u64(vreinterpret_u64_u8(vshrn_n_u16(vreinterpretq_u16_u8(m), 4)), 0);
    if (bits) {
      p += __builtin_ctzll(bits) >> 2;
      break;
    }
    p += 16;
  }
  if (*p == '"') {
    size_t len = p - s;
    if (len >= (1u << 24)) return false;   // lab limitation
    *tape = S2_TAG('"') | ((uint64_t)len << 32) | (pos + 1);
    return true;
  }
  if (*p < 0x20) return false;
  size_t pre = p - s;
  memcpy(strbuf + *sb, s, pre);
  int64_t n = s2_unescape(p, strbuf + *sb + pre);
  if (n < 0) return false;
  size_t len = pre + (size_t)n;
  if (len >= (1u << 24)) return false;
  *tape = S2_TAG('e') | ((uint64_t)len << 32) | (uint64_t)*sb;
  *sb += len;
  return true;
}
