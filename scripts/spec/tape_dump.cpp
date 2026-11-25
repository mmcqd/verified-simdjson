// Dump driver for the Stage 2 statement test (scripts/spec/check_json_spec.py `tape` mode).
//
//   build/tapespec/tape_dump LISTFILE OUTDIR
//
// Runs exactly the promoted pipeline: the verified Stage 1 (asm/stage1.S, `simdjson_stage1_lut`)
// and then Stage 2 (asm/stage2.S, `simdjson_stage2`) on Stage 1's own output, with the buffer
// sizes and padding documented in the two kernels' headers. For each path in LISTFILE prints
// "A" (and writes OUTDIR/<k>.tape, the returned number of little-endian 64-bit words, and
// OUTDIR/<k>.strbuf, the whole string-buffer capacity) or "R" (Stage 1 or Stage 2 failed).
//
// Unlike `s2lab dump`, this does not rebuild an "extended" index list by hand: the promoted
// Stage 1 already emits closing quotes, backslash bitmap and bs_start (`s2lab`'s `prepare` adds
// the closing quotes a second time, so every input with a string comes out as "X").
//
// Hostile memory: the 64 input padding bytes cycle through 17 adversarial values, the bitmap
// word past the last and all unwritten tape / string-buffer bytes are garbage, so a kernel that
// reads padding or relies on zeroed output would show up as a mismatch.
//
// Build: see `build_dump` in scripts/spec/check_json_spec.py.
#include "verified_simdjson.h"
#include "s2_tables.h"
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <vector>

extern "C" int64_t simdjson_stage2(const uint8_t *buf, size_t len, uint32_t *idx, size_t n, uint64_t *tape,
                                   uint8_t *strbuf, const uint64_t *ext, const uint8_t *tables);

static uint32_t g_lut[SIMDJSON_STAGE1_LUT_U32_COUNT];

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: tape_dump LISTFILE OUTDIR\n"); return 2; }
  simdjson_stage1_init_lut(g_lut);
  const uint8_t *tables = s2_tables(true);
  static const uint8_t pads[] = {' ', '9', '"', 'e', ']', 0, '.', '\\', ',', '[', '{', '-', 't', ':', '}', '0', 0xff};
  std::ifstream list(argv[1]);
  std::string path;
  size_t k = 0;
  while (std::getline(list, path)) {
    if (path.empty()) continue;
    std::ifstream f(path, std::ios::binary);
    std::string raw((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    size_t len = raw.size();
    std::vector<uint8_t> buf(len + 64, pads[k % sizeof(pads)]);
    memcpy(buf.data(), raw.data(), len);
    std::vector<uint32_t> idx(len + SIMDJSON_STAGE1_OUT_SLACK_U32 + 8 + 8, 0xdeadbeef);
    size_t bmw = (len + 63) / 64;
    std::vector<uint64_t> bitmap(bmw + 1, ~0ull);       // word past the last: hostile
    uint64_t extra[2] = {(uint64_t)bitmap.data(), 0};
    std::vector<uint64_t> tape(2 * len + 64, 0xa5a5a5a5a5a5a5a5ull);
    std::vector<uint8_t> strbuf(3 * len + 64, 0xa5);
    int64_t n = simdjson_stage1_lut(buf.data(), len, idx.data(), g_lut, extra);
    int64_t r = -1;
    if (n >= 0) r = simdjson_stage2(buf.data(), len, idx.data(), (size_t)n, tape.data(), strbuf.data(), extra, tables);
    if (r < 0) {
      if (r != -1) { fprintf(stderr, "stage2 returned %lld on %s\n", (long long)r, path.c_str()); return 3; }
      std::cout << "R\n";
    } else {
      std::string base = std::string(argv[2]) + "/" + std::to_string(k);
      std::ofstream(base + ".tape", std::ios::binary).write((const char *)tape.data(), (std::streamsize)(8 * r));
      std::ofstream(base + ".strbuf", std::ios::binary).write((const char *)strbuf.data(), (std::streamsize)strbuf.size());
      std::cout << "A\n";
    }
    k++;
  }
  return 0;
}
