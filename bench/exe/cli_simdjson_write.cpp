// simdjson dom::parser, writing its result: read standard input, parse to the DOM tape, and
// write the tape and the used part of the string buffer to standard output, in the layout
// exe/simdjson uses: [u64 nwords] [u64 nstr] [tape] [string bytes]. The used length is found the
// way the trimmed-output experiment (scripts/exp_exe_trim.py) finds it: one walk over the tape.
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
  for (uint64_t i = 1; i + 1 < nwords; i++) {
    uint64_t w = tape[i];
    uint8_t tag = (uint8_t)(w >> 56);
    if (tag == '"') {
      uint64_t off = w & 0x00ffffffffffffffull;
      uint32_t n;
      memcpy(&n, str + off, 4);
      if (off + n + 5 > used) used = off + n + 5;
    } else if (tag == 'l' || tag == 'u' || tag == 'd') {
      i++;
    }
  }
  uint64_t header[2] = {nwords, used};
  write_all(header, 16);
  write_all(tape, nwords * 8);
  write_all(str, used);
  return 0;
}
