// simdjson dom::parser, writing its result: read standard input, parse to the DOM tape, and
// write the tape and the used part of the string buffer to standard output, in the layout
// exe/simdjson uses: [u64 nwords] [u64 nstr] [tape] [string bytes]. The used length is found
// by one walk over the tape, matching exe/simdjson's .Lexe_used subroutine.
// Exit 0 if it parsed, 1 if not.
#include "read_all.h"
#include "simdjson.h"
static void write_all(const void *p, size_t n) {
  const char *c = (const char *)p;
  while (n) {
    ssize_t w = write(1, c, n);
    if (w <= 0) _exit(3);
    c += w;
    n -= (size_t)w;
  }
}
int main() {
  size_t len;
  char *buf = read_all(simdjson::SIMDJSON_PADDING, &len);
  simdjson::dom::parser parser;
  simdjson::dom::element doc;
  if (parser.parse(reinterpret_cast<const uint8_t *>(buf), len, false).get(doc)) return 1;
  const uint64_t *tape = parser.doc.tape.get();
  const uint8_t *str = parser.doc.string_buf.get();
  uint64_t nwords = tape[0] & 0x00ffffffffffffffull, used = 0;
  const uint64_t *p = tape + 1;
  const uint64_t *end = tape + nwords - 1;
  while (p < end) {
    uint64_t w = *p++;
    uint8_t tag = (uint8_t)(w >> 56);
    if (tag == '"') {
      uint64_t off = w & 0x00ffffffffffffffull;
      uint32_t n;
      memcpy(&n, str + off, 4);
      if (off + n + 5 > used) used = off + n + 5;
    } else if (tag == 'l' || tag == 'u' || tag == 'd') {
      // Keep the skip as a branch (matching exe/simdjson's .Lexe_used) rather than a
      // branchless csel, which otherwise creates a ~9-cycle serial load-to-address chain.
      asm volatile("" : "+r"(p));
      p++;
    }
  }
  uint64_t header[2] = {nwords, used};
  write_all(header, 16);
  write_all(tape, nwords * 8);
  write_all(str, used);
  return 0;
}
