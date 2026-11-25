// c1: c0 + O(1) strings. Assumes Stage 1 also emits each string's CLOSING quote index, reports
// whether any string holds an unescaped control byte, and provides a backslash bitmap. A string
// is then a subtraction; only strings that really contain a backslash are decoded.
#include "s2_scalar.h"

namespace {
struct Frame { uint32_t open; uint8_t kind; };

// Any backslash strictly between byte offsets a and b (a < b)?
inline bool has_bs(const uint64_t *m, uint32_t a, uint32_t b) {
  uint32_t wa = a >> 6, wb = b >> 6;
  uint64_t lo = ~0ull << (a & 63), hi = ~(~0ull << (b & 63));
  if (wa == wb) return (m[wa] & lo & hi) != 0;
  if (m[wa] & lo) return true;
  for (uint32_t w = wa + 1; w < wb; w++) if (m[w]) return true;
  return (m[wb] & hi) != 0;
}

// String with opening quote at `pos` and closing quote at `close`.
inline bool string_q(const uint8_t *buf, uint32_t pos, uint32_t close, uint64_t *tape, uint8_t *strbuf,
                     size_t *sb, const S1Ext *ext) {
  size_t len = close - pos - 1;
  if (len >= (1u << 24)) return false;
  if (!ext->any_backslash || !has_bs(ext->bsmask, pos, close)) {
    *tape = S2_TAG('"') | ((uint64_t)len << 32) | (pos + 1);
    return true;
  }
  int64_t n = s2_unescape(buf + pos + 1, strbuf + *sb);
  if (n < 0) return false;
  *tape = S2_TAG('e') | ((uint64_t)n << 32) | (uint64_t)*sb;
  *sb += (size_t)n;
  return true;
}
}

int64_t s2_c1(const uint8_t *buf, size_t len, const uint32_t *idx, size_t n, uint64_t *tape,
              uint8_t *strbuf, const S1Ext *ext) {
  if (ext->ctrl_in_string) return S2_ERR_SYNTAX;
  idx = ext->idxq; n = ext->n_idxq;
  Frame stack[S2_MAX_DEPTH];
  size_t depth = 0, i = 0, t = 1, sb = 0;
  uint32_t pos;
  uint8_t c;

#define NEXT() do { if (i >= n) return S2_ERR_SYNTAX; pos = idx[i++]; c = buf[pos]; } while (0)
#define SCALAR()                                                                         \
  do {                                                                                   \
    if (c == '"') { if (!string_q(buf, pos, idx[i++], &tape[t], strbuf, &sb, ext)) return S2_ERR_SYNTAX; t += 1; } \
    else if (c == 't' || c == 'f' || c == 'n') { if (!s2_literal(buf, pos, &tape[t])) return S2_ERR_SYNTAX; t += 1; } \
    else { if (!s2_number(buf, pos, &tape[t])) return S2_ERR_SYNTAX; t += 2; }           \
  } while (0)
#define OPEN(k)                                                                          \
  do {                                                                                   \
    if (depth == S2_MAX_DEPTH) return S2_ERR_DEPTH;                                      \
    stack[depth].open = (uint32_t)t; stack[depth].kind = (k); depth++; t++;              \
  } while (0)
#define CLOSE(k)                                                                         \
  do {                                                                                   \
    depth--;                                                                             \
    uint32_t o = stack[depth].open;                                                      \
    tape[o] = S2_TAG(k == '}' ? '{' : '[') | t;                                          \
    tape[t] = S2_TAG(k) | o; t++;                                                        \
  } while (0)

  NEXT();
  if (c == '{') goto object_begin;
  if (c == '[') goto array_begin;
  {
    // Root scalar: nothing in the input terminates it, so parse a space-padded copy.
    if (i != n) return S2_ERR_SYNTAX;
    size_t l = len - pos;
    if (c == '"') { SCALAR(); goto document_end; }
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

object_begin:
  OPEN('{');
  NEXT();
  if (c == '}') { CLOSE('}'); goto scope_end; }
  if (c != '"') return S2_ERR_SYNTAX;
object_field:
  if (!string_q(buf, pos, idx[i++], &tape[t], strbuf, &sb, ext)) return S2_ERR_SYNTAX;
  t++;
  NEXT();
  if (c != ':') return S2_ERR_SYNTAX;
  NEXT();
  if (c == '{') goto object_begin;
  if (c == '[') goto array_begin;
  if (c == '}' || c == ']' || c == ',' || c == ':') return S2_ERR_SYNTAX;
  SCALAR();
object_continue:
  NEXT();
  if (c == ',') { NEXT(); if (c != '"') return S2_ERR_SYNTAX; goto object_field; }
  if (c == '}') { CLOSE('}'); goto scope_end; }
  return S2_ERR_SYNTAX;

array_begin:
  OPEN('[');
  NEXT();
  if (c == ']') { CLOSE(']'); goto scope_end; }
array_value:
  if (c == '{') goto object_begin;
  if (c == '[') goto array_begin;
  if (c == '}' || c == ']' || c == ',' || c == ':') return S2_ERR_SYNTAX;
  SCALAR();
array_continue:
  NEXT();
  if (c == ',') { NEXT(); goto array_value; }
  if (c == ']') { CLOSE(']'); goto scope_end; }
  return S2_ERR_SYNTAX;

scope_end:
  if (depth == 0) goto document_end;
  if (stack[depth - 1].kind == '[') goto array_continue;
  goto object_continue;

document_end:
  if (i != n) return S2_ERR_SYNTAX;
  tape[0] = S2_TAG('r') | t;
  tape[t++] = S2_TAG('r');
  return (int64_t)t;
}
