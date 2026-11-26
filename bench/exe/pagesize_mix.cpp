// Probe (Linux): Stage 1 + Stage 2 speed for every assignment of page size to the five buffers.
//
//   pagesize_mix TABLES FILE
//
// Two sets of buffers are made, each buffer its own mmap at a 2 MiB boundary: set H advised onto
// transparent huge pages (2 MiB), set S advised off them (4 KB pages). The file is parsed with
// each of the 32 ways of taking every buffer from H or S, interleaved round by round. Output:
// how much of each buffer really is on huge pages, then one line per combination: a five-letter
// code (buf, tape, bitmap, idx, strbuf; H or S) and GB/s for both stages and for Stage 1 alone.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iterator>
#include <string>
#include <vector>

#include <alloca.h>
#include <sys/mman.h>

#ifdef __APPLE__
#define KERNEL(name)
#else
#define KERNEL(name) __asm__("_" #name)
#endif
extern "C" int64_t simdjson_stage1_lut(const uint8_t *buf, size_t len, uint32_t *out,
                                       const uint32_t *lut, uint64_t *extra) KERNEL(simdjson_stage1_lut);
extern "C" int64_t simdjson_stage2(const uint8_t *buf, size_t len, uint32_t *idx, size_t n,
                                   uint64_t *tape, uint8_t *strbuf, const uint64_t *ext,
                                   const uint8_t *tables) KERNEL(simdjson_stage2);

alignas(64) static uint32_t g_lut[6144];
alignas(64) static uint8_t g_tables[13392];

static void init_lut() {
  for (uint32_t m = 0; m < 256; m++) {
    uint32_t tmp[8] = {0, 0, 0, 0, 0, 0, 0, 0}, k = 0;
    for (uint32_t b = 0; b < 8; b++)
      if ((m >> b) & 1u) tmp[k++] = b;
    for (uint32_t c = 0; c < 4; c++)
      for (uint32_t j = 0; j < 4; j++) g_lut[c * 1024 + m * 4 + j] = tmp[j] + c * 8u;
    for (uint32_t j = 0; j < 8; j++) g_lut[4096 + m * 8 + j] = tmp[j];
  }
}

static std::string read_file(const char *p) {
  std::ifstream f(p, std::ios::binary);
  if (!f) { fprintf(stderr, "cannot read %s\n", p); exit(2); }
  return std::string((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}

static uint8_t *block(size_t bytes, bool huge) {
  const size_t A = size_t(2) << 20;
  size_t total = ((bytes + A - 1) & ~(A - 1)) + A;
  void *m = mmap(nullptr, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (m == MAP_FAILED) { fprintf(stderr, "mmap failed\n"); exit(3); }
  uint8_t *p = (uint8_t *)(((uintptr_t)m + A - 1) & ~(uintptr_t)(A - 1));
  madvise(m, total, huge ? MADV_HUGEPAGE : MADV_NOHUGEPAGE);
  memset(m, 0, total);
  return p;
}

// kB of transparent huge pages in the mapping that contains p (from /proc/self/smaps)
static long huge_kb(const uint8_t *p) {
  std::ifstream f("/proc/self/smaps");
  std::string line;
  bool in = false;
  while (std::getline(f, line)) {
    unsigned long lo, hi;
    if (sscanf(line.c_str(), "%lx-%lx ", &lo, &hi) == 2 && line.find('-') < 20 && line.find(' ') > line.find('-'))
      in = (uintptr_t)p >= lo && (uintptr_t)p < hi;
    else if (in && line.rfind("AnonHugePages:", 0) == 0)
      return atol(line.c_str() + 14);
  }
  return -1;
}

enum { BUF, TAPE, BITMAP, IDX, STRBUF, NBUF };
static const char *bname[NBUF] = {"buf", "tape", "bitmap", "idx", "strbuf"};
struct Layout { uint8_t *p[NBUF]; };

static int64_t parse(const Layout &l, size_t len, bool stage1_only) {
  uint64_t extra[2] = {(uint64_t)l.p[BITMAP], 0};
  int64_t n = simdjson_stage1_lut(l.p[BUF], len, (uint32_t *)l.p[IDX], g_lut, extra);
  if (stage1_only || n <= 0) return n;
  return simdjson_stage2(l.p[BUF], len, (uint32_t *)l.p[IDX], (size_t)n, (uint64_t *)l.p[TAPE], l.p[STRBUF], extra, g_tables);
}

int main(int argc, char **argv) {
  if (argc != 3) { fprintf(stderr, "usage: pagesize_mix TABLES FILE\n"); return 2; }
  std::string tb = read_file(argv[1]);
  memcpy(g_tables, tb.data(), sizeof g_tables);
  init_lut();
  std::string raw = read_file(argv[2]);
  size_t len = raw.size();
  size_t sz[NBUF] = {len + 64, 16 * (len + 1), 8 * (len / 64 + 2), 4 * (len + 16), 3 * len + 64};
  Layout set[2];
  for (int h = 0; h < 2; h++)
    for (int b = 0; b < NBUF; b++) set[h].p[b] = block(sz[b], h == 1);
  for (int h = 0; h < 2; h++) memcpy(set[h].p[BUF], raw.data(), len);
  for (int b = 0; b < NBUF; b++)
    printf("# %-6s %9zu bytes  S %p (%ld kB huge)  H %p (%ld kB huge)\n", bname[b], sz[b], (void *)set[0].p[b],
           huge_kb(set[0].p[b]), (void *)set[1].p[b], huge_kb(set[1].p[b]));
  using clk = std::chrono::steady_clock;
  volatile uint64_t sink = 0;
  size_t rounds = 60;
  std::vector<double> res[2];
  for (int s1 = 0; s1 < 2; s1++) {
    std::vector<std::vector<double>> t(32);
    for (size_t r = 0; r < rounds + 1; r++)
      for (int k = 0; k < 32; k++) {
        int c = (k + (int)r * 7) % 32;
        Layout l;
        for (int b = 0; b < NBUF; b++) l.p[b] = set[(c >> b) & 1].p[b];
        auto t0 = clk::now();
        sink = sink + (uint64_t)parse(l, len, s1);
        auto t1 = clk::now();
        if (r >= 1) t[c].push_back(std::chrono::duration<double, std::nano>(t1 - t0).count());
      }
    for (int c = 0; c < 32; c++) {
      std::sort(t[c].begin(), t[c].end());
      res[s1].push_back((double)len / t[c][t[c].size() / 2]);
    }
  }
  for (int c = 0; c < 32; c++) {
    char code[NBUF + 1] = {0};
    for (int b = 0; b < NBUF; b++) code[b] = ((c >> b) & 1) ? 'H' : 'S';
    printf("%s %.2f %.2f\n", code, res[0][c], res[1][c]);
  }
  return 0;
}
