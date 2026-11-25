// Differential fuzzer for two stage1x variants (A = reference, B = candidate): return value,
// indices, backslash bitmap and bs_start must agree on inputs that mix ASCII, backslash and
// UTF-8 (valid and invalid) runs of every length, so that every mode switch is exercised.
#include "verified_simdjson.h"
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
extern "C" int64_t s1x_A(const uint8_t *, size_t, uint32_t *, const uint32_t *, uint64_t *);
extern "C" int64_t s1x_B(const uint8_t *, size_t, uint32_t *, const uint32_t *, uint64_t *);
static uint64_t rng = 0x243f6a8885a308d3ull;
static uint64_t nx() { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
int main(int argc, char **argv) {
  static uint32_t lut[SIMDJSON_STAGE1_LUT_U32_COUNT];
  simdjson_stage1_init_lut(lut);
  long iters = argc > 1 ? atol(argv[1]) : 300000;
  static const char *ascii[] = {"{\"key\":\"value\",", "[1,2,3],", "true,", " \n\t", "\"\"", "null", "-1.5e3,", "\"a b c\":",
                                "{}", "[]", "x", "\"", ",", ":", "0123456789"};
  static const char *bs[] = {"\"a\\\"b\"", "\\\\", "\\", "\"\\n\\t\"", "\"http:\\/\\/t.co\\/x\"", "\\\"", "\"\\u00e9\","};
  static const char *u8[] = {"\"\xc3\xa9\"", "\xe2\x82\xac", "\xf0\x9f\x98\x80", "\"\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e\"",
                             "\xc3", "\xe2\x82", "\xf0\x9f\x98", "\x80", "\xed\xa0\x80", "\xc0\xaf", "\xff"};
  long bad = 0, errs[4] = {0, 0, 0, 0};
  for (long it = 0; it < iters; it++) {
    std::string raw;
    int nseg = 1 + (int)(nx() % 10);
    int flavor = (int)(nx() % 8);            // bias whole documents: mostly clean, mostly valid UTF-8, ...
    for (int sgi = 0; sgi < nseg; sgi++) {
      int kind = (int)(nx() % 10);
      size_t reps = (nx() % 4 == 0) ? nx() % 120 : nx() % 12;
      for (size_t r = 0; r < reps; r++) {
        if (kind < 6) raw += ascii[nx() % 15];
        else if (kind < 8) raw += (flavor & 1) ? ascii[nx() % 15] : bs[nx() % 7];
        else raw += (flavor & 2) ? ascii[nx() % 15] : u8[nx() % ((flavor & 4) ? 4 : 11)];
      }
      if (nx() % 3 == 0) raw.append(nx() % 300, ' ');
    }
    size_t len = raw.size();
    std::vector<uint8_t> buf(len + 64, (uint8_t)nx());
    memcpy(buf.data(), raw.data(), len);
    std::vector<uint32_t> ia(len + 32, 0), ib(len + 32, 0);
    std::vector<uint64_t> ba(len / 64 + 2, 0), bb(len / 64 + 2, 0xdeadbeefdeadbeefull);
    uint64_t ea[2] = {(uint64_t)ba.data(), 0}, eb[2] = {(uint64_t)bb.data(), 0};
    int64_t ra = s1x_A(buf.data(), len, ia.data(), lut, ea);
    int64_t rb = s1x_B(buf.data(), len, ib.data(), lut, eb);
    errs[ra >= 0 ? 0 : (int)-ra]++;
    bool same = ra == rb;
    if (same && ra > 0) {
      same = memcmp(ia.data(), ib.data(), (size_t)ra * 4) == 0 && ea[1] == eb[1];
      size_t nblk = (len + 63) / 64;
      for (size_t k = 0; same && k < nblk; k++) same = ba[k] == bb[k];
      // B must not write past the last block's word
      same = same && bb[nblk] == 0xdeadbeefdeadbeefull;
    }
    if (!same) {
      if (bad < 10) {
        fprintf(stderr, "MISMATCH it=%ld len=%zu ra=%lld rb=%lld bs_start %llu vs %llu\n", it, len, (long long)ra,
                (long long)rb, (unsigned long long)ea[1], (unsigned long long)eb[1]);
        if (ra > 0 && rb > 0)
          for (int64_t k = 0; k < ra && k < rb; k++)
            if (ia[k] != ib[k]) { fprintf(stderr, "  first idx diff at %lld: %u vs %u\n", (long long)k, ia[k], ib[k]); break; }
        for (size_t k = 0; k < (len + 63) / 64; k++)
          if (ba[k] != bb[k]) { fprintf(stderr, "  first bitmap diff at word %zu: %llx vs %llx\n", k,
                                        (unsigned long long)ba[k], (unsigned long long)bb[k]); break; }
      }
      bad++;
    }
  }
  printf("s1x_diff: %ld inputs (ok %ld, unclosed %ld, utf8 %ld), MISMATCH=%ld\n", iters, errs[0], errs[1], errs[2], bad);
  return bad ? 1 : 0;
}
