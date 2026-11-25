// c0: baseline. simdjson-style goto state machine over the Stage 1 indices, zero-copy strings,
// scalar number parsing. Clear rather than clever: it is the lab's reference for the tape format.
#include "s2_scalar.h"

namespace {
struct Frame { uint32_t open; uint8_t kind; };
}

int64_t s2_c0(const uint8_t *buf, size_t len, const uint32_t *idx, size_t n, uint64_t *tape,
              uint8_t *strbuf, const S1Ext *) {
  Frame stack[S2_MAX_DEPTH];
  size_t depth = 0, i = 0, t = 1, sb = 0;
  uint32_t pos;
  uint8_t c;

#define NEXT() do { if (i >= n) return S2_ERR_SYNTAX; pos = idx[i++]; c = buf[pos]; } while (0)
#define SCALAR()                                                                         \
  do {                                                                                   \
    if (c == '"') { if (!s2_string_scan(buf, pos, &tape[t], strbuf, &sb)) return S2_ERR_SYNTAX; t += 1; } \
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
  if (!s2_string_scan(buf, pos, &tape[t], strbuf, &sb)) return S2_ERR_SYNTAX;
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
