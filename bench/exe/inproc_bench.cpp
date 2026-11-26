// In-process parse benchmark that builds the same way on macOS and on Linux.
//
//   inproc_bench TABLES FILE...
//
// TABLES is build/tapespec/tables.bin, the Stage 2 table block the executable embeds. For each
// FILE the input is read once and every parser's memory is allocated and touched before the
// clock starts; the timed region is the parse call alone, repeated, with the parsers interleaved
// in rotating order. This is the measurement behind the macOS numbers (kernels called directly,
// warm reused buffers), as opposed to scripts/exe_bench.py, which times whole processes.
//
// Parsers:
//   verified   asm/stage1.S + asm/stage2.S, the two proved kernels, buffer sizes as in exe/simdjson,
//              each buffer its own allocation
//   stage1     the Stage 1 kernel alone (so Stage 2 is about verified - stage1)
//   v_exe      the kernels with the input and buffers placed exactly as exe/simdjson places them
//              (one block: input at a page boundary, then tape, bitmap, index array, string buffer)
//   v_aligned  the kernels with the input and every buffer starting at a 2 MiB boundary
//   simdjson   simdjson::dom::parser, reused
//   yyjson     yyjson_read_opts, flags 0, reused pool allocator
//   yy_insitu  the same with YYJSON_READ_INSITU; the input is restored outside the clock
//   sonic      sonic_json::Document on a reused MemoryPoolAllocator buffer
//
// One line per file:
//   file bytes rounds  then for each parser  median_ns best_ns

#include "simdjson.h"
#include "sonic/sonic.h"
#include "yyjson.h"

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

// as asm/stage1_lut.c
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

static void stats(std::vector<double> v, double *med, double *best) {
  std::sort(v.begin(), v.end());
  size_t m = v.size() / 2;
  *med = (v.size() & 1) ? v[m] : 0.5 * (v[m - 1] + v[m]);
  *best = v[0];
}

enum { VERIFIED, STAGE1, V_EXE, V_ALIGNED, SIMDJSON, YYJSON, YY_INSITU, SONIC, NPARSERS };

// `bytes` of zeroed, touched memory starting at a 2 MiB boundary
static uint8_t *block(size_t bytes) {
  const size_t A = size_t(2) << 20;
  size_t total = ((bytes + A - 1) & ~(A - 1)) + A;
  void *m = mmap(nullptr, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (m == MAP_FAILED) { fprintf(stderr, "mmap failed\n"); exit(3); }
  uint8_t *p = (uint8_t *)(((uintptr_t)m + A - 1) & ~(uintptr_t)(A - 1));
#ifdef __linux__
  if (getenv("INPROC_HUGE")) madvise(p, total - A, MADV_HUGEPAGE);  // the run with 2 MiB pages
#endif
  memset(m, 0, total);
  return p;
}

struct Layout {
  uint8_t *buf, *strbuf;
  uint64_t *tape, *bitmap;
  uint32_t *idx;
};

static int64_t parse_at(const Layout &l, size_t len) {
  uint64_t extra[2] = {(uint64_t)l.bitmap, 0};
  int64_t n = simdjson_stage1_lut(l.buf, len, l.idx, g_lut, extra);
  if (n <= 0) return -1;
  return simdjson_stage2(l.buf, len, l.idx, (size_t)n, l.tape, l.strbuf, extra, g_tables);
}

static void bench_file(const char *path) {
  std::string raw = read_file(path);
  size_t len = raw.size();
  const char *name = strrchr(path, '/') ? strrchr(path, '/') + 1 : path;

  std::vector<uint8_t> buf(len + 64, 0);
  memcpy(buf.data(), raw.data(), len);

  // the kernels' buffers, sized as the executable sizes them
  std::vector<uint64_t> tape(2 * (len + 1), 0);
  std::vector<uint64_t> bitmap(len / 64 + 2, 0);
  std::vector<uint32_t> idx(len + 16, 0);
  std::vector<uint8_t> strbuf(3 * len + 64, 0);
  auto parse_verified = [&]() -> int64_t {
    uint64_t extra[2] = {(uint64_t)bitmap.data(), 0};
    int64_t n = simdjson_stage1_lut(buf.data(), len, idx.data(), g_lut, extra);
    if (n <= 0) return -1;
    return simdjson_stage2(buf.data(), len, idx.data(), (size_t)n, tape.data(), strbuf.data(), extra, g_tables);
  };

  // the executable's layout (asm/simdjson.S): the input in a buffer of whole MiB, then the work
  // area: 64 bytes, tape, bitmap, index array, string buffer
  size_t tape_b = 16 * (len + 1), bitmap_b = 8 * (len / 64 + 2), idx_b = 4 * (len + 16), str_b = 3 * len + 64;
  size_t bufsize = (size_t(1) << 20) * ((len + 64) / (size_t(1) << 20) + 1);
  Layout le, la;
  le.buf = block(bufsize + 64 + tape_b + bitmap_b + idx_b + str_b);
  le.tape = (uint64_t *)(le.buf + bufsize + 64);
  le.bitmap = (uint64_t *)((uint8_t *)le.tape + tape_b);
  le.idx = (uint32_t *)((uint8_t *)le.bitmap + bitmap_b);
  le.strbuf = (uint8_t *)le.idx + idx_b;
  memcpy(le.buf, raw.data(), len);
  la.buf = block(len + 64);
  la.tape = (uint64_t *)block(tape_b);
  la.bitmap = (uint64_t *)block(bitmap_b);
  la.idx = (uint32_t *)block(idx_b);
  la.strbuf = block(str_b);
  memcpy(la.buf, raw.data(), len);
  if (parse_at(le, len) <= 0 || parse_at(la, len) <= 0) { fprintf(stderr, "verified rejects %s\n", name); exit(1); }

  if (getenv("INPROC_ADDR"))  // where the separately allocated buffers landed
    printf("# %s addr buf %p tape %p bitmap %p idx %p strbuf %p\n", name, (void *)buf.data(), (void *)tape.data(),
           (void *)bitmap.data(), (void *)idx.data(), (void *)strbuf.data());
  simdjson::padded_string ps(raw.data(), len);
  simdjson::dom::parser sj;

  size_t yys_sz = yyjson_read_max_memory_usage(len, 0) + (64 << 10);
  size_t yyi_sz = yyjson_read_max_memory_usage(len, YYJSON_READ_INSITU) + (64 << 10);
  std::vector<uint8_t> yys_pool(yys_sz), yyi_pool(yyi_sz);

  // small files are parsed `batch` times per timed region; the in-situ parser needs a fresh
  // copy of the input each time, made outside the clock
  size_t batch = len <= 32768 ? std::max<size_t>(1, 65536 / (len + YYJSON_PADDING_SIZE)) : 1;
  size_t stride = (len + YYJSON_PADDING_SIZE + 63) & ~size_t(63);
  std::vector<char> ring(batch * stride, 0);
  auto reset_ring = [&]() {
    for (size_t b = 0; b < batch; b++) {
      memcpy(ring.data() + b * stride, raw.data(), len);
      memset(ring.data() + b * stride + len, 0, YYJSON_PADDING_SIZE);
    }
  };

  size_t sc_sz = len > (20u << 20) ? len * 6 + (4 << 20) : std::max<size_t>(4 << 20, len * 8 + (1 << 20));
  std::vector<uint8_t> sc_pool(sc_sz);
  auto *sc_alloc = new sonic_json::MemoryPoolAllocator<>(sc_pool.data(), sc_pool.size());
  auto *sc_doc = new sonic_json::Document(sc_alloc);

  // every parser must accept the file; and sonic must fit its buffer, or it would malloc
  if (parse_verified() <= 0) { fprintf(stderr, "verified rejects %s\n", name); exit(1); }
  {
    simdjson::dom::element el;
    if (sj.parse(ps).get(el)) { fprintf(stderr, "simdjson rejects %s\n", name); exit(1); }
    yyjson_alc alc;
    yyjson_alc_pool_init(&alc, yys_pool.data(), yys_pool.size());
    if (!yyjson_read_opts((char *)buf.data(), len, 0, &alc, nullptr)) { fprintf(stderr, "yyjson rejects %s\n", name); exit(1); }
    reset_ring();
    yyjson_alc_pool_init(&alc, yyi_pool.data(), yyi_pool.size());
    if (!yyjson_read_opts(ring.data(), len, YYJSON_READ_INSITU, &alc, nullptr)) { fprintf(stderr, "yy_insitu rejects %s\n", name); exit(1); }
    sc_doc->Parse((const char *)buf.data(), len);
    if (sc_doc->HasParseError()) { fprintf(stderr, "sonic rejects %s\n", name); exit(1); }
    if (sc_alloc->Capacity() > sc_sz) {
      sc_sz = sc_alloc->Capacity() + sc_alloc->Capacity() / 4 + (1 << 20);
      delete sc_doc;
      delete sc_alloc;
      sc_pool.assign(sc_sz, 0);
      sc_alloc = new sonic_json::MemoryPoolAllocator<>(sc_pool.data(), sc_pool.size());
      sc_doc = new sonic_json::Document(sc_alloc);
      sc_doc->Parse((const char *)buf.data(), len);
      if (sc_alloc->Capacity() > sc_sz) { fprintf(stderr, "sonic outgrows its buffer on %s\n", name); exit(1); }
    }
  }

  volatile uint64_t sink = 0;
  using clk = std::chrono::steady_clock;
  auto run = [&](int p) -> double {
    if (p == YY_INSITU) reset_ring();
    auto t0 = clk::now();
    for (size_t b = 0; b < batch; b++) {
      switch (p) {
        case VERIFIED: sink = sink + (uint64_t)parse_verified(); break;
        case STAGE1: {
          uint64_t extra[2] = {(uint64_t)bitmap.data(), 0};
          sink = sink + (uint64_t)simdjson_stage1_lut(buf.data(), len, idx.data(), g_lut, extra);
          break;
        }
        case V_EXE: sink = sink + (uint64_t)parse_at(le, len); break;
        case V_ALIGNED: sink = sink + (uint64_t)parse_at(la, len); break;
        case SIMDJSON: {
          simdjson::dom::element el;
          if (sj.parse(ps).get(el)) abort();
          sink = sink + (uint64_t)el.type();
          break;
        }
        case YYJSON: {
          yyjson_alc alc;
          yyjson_alc_pool_init(&alc, yys_pool.data(), yys_pool.size());
          yyjson_doc *d = yyjson_read_opts((char *)buf.data(), len, 0, &alc, nullptr);
          sink = sink + d->val_read;
          break;
        }
        case YY_INSITU: {
          yyjson_alc alc;
          yyjson_alc_pool_init(&alc, yyi_pool.data(), yyi_pool.size());
          yyjson_doc *d = yyjson_read_opts(ring.data() + b * stride, len, YYJSON_READ_INSITU, &alc, nullptr);
          sink = sink + d->val_read;
          break;
        }
        default:
          sc_alloc->Clear();
          sc_doc->Parse((const char *)buf.data(), len);
          sink = sink + (uint64_t)sc_doc->GetType();
      }
    }
    auto t1 = clk::now();
    return std::chrono::duration<double, std::nano>(t1 - t0).count() / (double)batch;
  };

  bool big = len > (20u << 20);
  size_t min_rounds = big ? 11 : 35, max_rounds = big ? 17 : 2000;
  double min_secs = big ? 1.5 : 0.35;
  std::vector<double> t[NPARSERS];
  for (int w = 0; w < 2; w++)
    for (int p = 0; p < NPARSERS; p++) (void)run(p);
  auto start = clk::now();
  size_t rounds = 0;
  for (size_t r = 0; r < max_rounds; r++) {
    for (int k = 0; k < NPARSERS; k++) {
      int p = (k + (int)r) % NPARSERS;
      t[p].push_back(run(p));
    }
    rounds = r + 1;
    if (rounds >= min_rounds && std::chrono::duration<double>(clk::now() - start).count() >= min_secs) break;
  }
  printf("%s %zu %zu", name, len, rounds);
  for (int p = 0; p < NPARSERS; p++) {
    double med, best;
    stats(t[p], &med, &best);
    printf(" %.0f %.0f", med, best);
  }
  printf("\n");
#ifdef __linux__
  {  // how much of this process is on transparent huge pages right now
    std::ifstream f("/proc/self/smaps_rollup");
    std::string line;
    while (std::getline(f, line))
      if (line.rfind("AnonHugePages:", 0) == 0 || line.rfind("Rss:", 0) == 0) printf("# %s %s\n", name, line.c_str());
  }
#endif
  fflush(stdout);
  delete sc_doc;
  delete sc_alloc;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: inproc_bench TABLES FILE...\n"); return 2; }
  std::string tb = read_file(argv[1]);
  if (tb.size() != sizeof g_tables) { fprintf(stderr, "%s: not the 13392-byte table block\n", argv[1]); return 2; }
  memcpy(g_tables, tb.data(), sizeof g_tables);
  init_lut();
  for (int i = 2; i < argc; i++) bench_file(argv[i]);
  return 0;
}
