// Probe (Linux): what exe/simdjson would see on a system with transparent huge pages always on.
//
//   exe_thp_emul TABLES FILE...
//
// The executable takes one contiguous heap from `brk`: the input buffer, then tape, bitmap,
// index array and string buffer. With huge pages always on, every 2 MiB-aligned stretch that
// lies wholly inside the heap is a huge page and the two ends are 4 KB pages; where the heap
// starts within a 2 MiB stretch is random. This lays the buffers out the same way in a mapping
// advised onto huge pages, for each starting offset 0, 128 KiB, ... < 2 MiB, and times the
// kernels. For comparison the same layout on 4 KB pages only. Output per file: GB/s on 4 KB
// pages, then per offset GB/s and which page size the used parts of tape and strings are on.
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

struct Layout { uint8_t *buf, *tape, *bitmap, *idx, *strbuf; size_t heap; };

// a mapping of exactly `size` bytes starting `off` bytes after a 2 MiB boundary
static uint8_t *heap_at(size_t off, size_t size, bool huge) {
  const size_t A = size_t(2) << 20;
  size_t total = size + 3 * A;
  uint8_t *m = (uint8_t *)mmap(nullptr, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (m == MAP_FAILED) { fprintf(stderr, "mmap failed\n"); exit(3); }
  uint8_t *start = (uint8_t *)(((uintptr_t)m + A - 1) & ~(uintptr_t)(A - 1)) + off;
  size = (size + 4095) & ~size_t(4095);
  munmap(m, (size_t)(start - m));
  munmap(start + size, (size_t)(m + total - (start + size)));
  madvise(start, size, huge ? MADV_HUGEPAGE : MADV_NOHUGEPAGE);
  memset(start, 0, size);
  return start;
}

static Layout layout(const std::string &raw, size_t off, bool huge) {
  size_t len = raw.size();
  size_t tape_b = 16 * (len + 1), bitmap_b = 8 * (len / 64 + 2), idx_b = 4 * (len + 16), str_b = 3 * len + 64;
  size_t bufsize = (size_t(1) << 20) * ((len + 64) / (size_t(1) << 20) + 1);
  Layout l;
  l.heap = bufsize + ((64 + tape_b + bitmap_b + idx_b + str_b + 4095) & ~size_t(4095));
  l.buf = heap_at(off, l.heap, huge);
  l.tape = l.buf + bufsize + 64;
  l.bitmap = l.tape + tape_b;
  l.idx = l.bitmap + bitmap_b;
  l.strbuf = l.idx + idx_b;
  memcpy(l.buf, raw.data(), len);
  return l;
}

static int64_t parse(const Layout &l, size_t len) {
  uint64_t extra[2] = {(uint64_t)l.bitmap, 0};
  int64_t n = simdjson_stage1_lut(l.buf, len, (uint32_t *)l.idx, g_lut, extra);
  if (n <= 0) return n;
  return simdjson_stage2(l.buf, len, (uint32_t *)l.idx, (size_t)n, (uint64_t *)l.tape, l.strbuf, extra, g_tables);
}

// is the byte at p inside a 2 MiB-aligned stretch wholly within [lo, hi)?
static char page_of(const uint8_t *p, const uint8_t *lo, const uint8_t *hi) {
  const uintptr_t A = uintptr_t(2) << 20;
  uintptr_t a = (uintptr_t)p & ~(A - 1);
  return (a >= (uintptr_t)lo && a + A <= (uintptr_t)hi) ? 'H' : 's';
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: exe_thp_emul TABLES FILE...\n"); return 2; }
  std::string tb = read_file(argv[1]);
  memcpy(g_tables, tb.data(), sizeof g_tables);
  init_lut();
  using clk = std::chrono::steady_clock;
  volatile uint64_t sink = 0;
  for (int a = 2; a < argc; a++) {
    std::string raw = read_file(argv[a]);
    size_t len = raw.size();
    std::vector<Layout> ls = {layout(raw, 0, false)};
    for (size_t off = 0; off < (size_t(2) << 20); off += size_t(128) << 10) ls.push_back(layout(raw, off, true));
    int64_t nwords = parse(ls[0], len);
    if (nwords <= 0) { fprintf(stderr, "rejected %s\n", argv[a]); return 1; }
    // bytes of the string buffer in use: the end of the last string
    size_t used = 0;
    const uint64_t *tape = (const uint64_t *)ls[0].tape;
    for (int64_t i = 1; i + 1 < nwords; i++) {
      uint8_t tag = (uint8_t)(tape[i] >> 56);
      if (tag == '"') {
        uint64_t o = tape[i] & 0x00ffffffffffffffull;
        uint32_t n;
        memcpy(&n, ls[0].strbuf + o, 4);
        if (o + n + 5 > used) used = o + n + 5;
      } else if (tag == 'l' || tag == 'u' || tag == 'd') i++;
    }
    size_t rounds = len > (20u << 20) ? 7 : 40;
    std::vector<std::vector<double>> t(ls.size());
    for (size_t r = 0; r < rounds + 1; r++)
      for (size_t k = 0; k < ls.size(); k++) {
        size_t c = (k + r * 5) % ls.size();
        auto t0 = clk::now();
        sink = sink + (uint64_t)parse(ls[c], len);
        auto t1 = clk::now();
        if (r >= 1) t[c].push_back(std::chrono::duration<double, std::nano>(t1 - t0).count());
      }
    const char *name = strrchr(argv[a], '/') ? strrchr(argv[a], '/') + 1 : argv[a];
    printf("%s heap %.1f MiB, tape used %.2f MiB, strings used %.2f MiB\n ", name, ls[0].heap / 1048576.0,
           nwords * 8 / 1048576.0, used / 1048576.0);
    for (size_t c = 0; c < ls.size(); c++) {
      std::sort(t[c].begin(), t[c].end());
      double g = (double)len / t[c][t[c].size() / 2];
      if (c == 0) { printf(" 4KB %.2f |", g); continue; }
      const Layout &l = ls[c];
      const uint8_t *hi = l.buf + l.heap;
      // page size under the first and last used byte of the tape and of the strings
      printf(" %.2f:%c%c/%c%c", g, page_of(l.tape, l.buf, hi), page_of(l.tape + nwords * 8 - 1, l.buf, hi),
             page_of(l.strbuf, l.buf, hi), used ? page_of(l.strbuf + used - 1, l.buf, hi) : '-');
    }
    printf("\n");
    fflush(stdout);
    for (auto &l : ls) munmap(l.buf, l.heap);
  }
  return 0;
}
