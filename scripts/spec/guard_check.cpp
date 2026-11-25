// Memory-contract test for Stage 2 (asm/stage2.S): does the kernel stay inside exactly the
// memory its theorem will grant it?
//
//   build/tapespec/guard_check LISTFILE [prefixes]
//
// With `prefixes`, every prefix (up to 256 bytes) of every input is run as well, under every
// padding pattern below: truncated documents are where the kernel reads past the last index
// and where the contents of the padding matter.
//
// For every input in LISTFILE the pipeline runs three times: once with ordinary buffers
// (reference result), and twice with every region Stage 2 is given placed against inaccessible
// guard pages -- first with each region's END on a page boundary followed by a PROT_NONE page,
// then with each region's START preceded by one -- at exactly the sizes the contract states:
//
//   buf      len + 64 bytes                      read-only
//   idx      (n + 8) uint32_t                    read-write (the kernel writes 8 sentinels)
//   tape     (2 n + 2) uint64_t                  read-write
//   strbuf   3 len + 64 bytes                    read-write
//   ext      2 uint64_t                          read-only
//   bitmap   ((len + 63) / 64 + 1) uint64_t      read-only
//   tables   13392 bytes                         read-only
//
// (n = Stage 1's index count.) Any access outside a region, or a write to a read-only one,
// kills the process with SIGSEGV/SIGBUS; the handler reports the input being run. The guarded
// runs must also return what the reference run returned and produce the same tape words.
//
// The 64 padding bytes after the input are hostile: they cycle through the patterns in `pads`
// (single repeated bytes, and JSON-looking text such as "true,true,..." that would be parsed as
// further values by a kernel that trusted the padding).
#include "verified_simdjson.h"
#include "s2_tables.h"
#include <csignal>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <iterator>
#include <string>
#include <sys/mman.h>
#include <unistd.h>
#include <vector>

extern "C" int64_t simdjson_stage2(const uint8_t *buf, size_t len, uint32_t *idx, size_t n, uint64_t *tape,
                                   uint8_t *strbuf, const uint64_t *ext, const uint8_t *tables);

static uint32_t g_lut[SIMDJSON_STAGE1_LUT_U32_COUNT];
static const char *g_current = "?";
static const char *g_phase = "?";

static void on_fault(int sig) {
  char msg[512];
  int k = snprintf(msg, sizeof msg, "FAULT (signal %d) in %s run on %s\n", sig, g_phase, g_current);
  (void)!write(2, msg, (size_t)k);
  _exit(3);
}

struct Region {
  uint8_t *base = nullptr;   // mapping start
  size_t maplen = 0;
  uint8_t *p = nullptr;      // the region itself
  size_t size = 0;
};

// A region of exactly `size` bytes with a PROT_NONE page right after it (at_end) or right before it.
static Region make(size_t size, bool at_end) {
  size_t page = (size_t)getpagesize();
  size_t body = (size + page - 1) / page * page;
  if (body == 0) body = page;
  Region r;
  r.maplen = body + 2 * page;
  r.base = (uint8_t *)mmap(nullptr, r.maplen, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (r.base == MAP_FAILED) { perror("mmap"); exit(2); }
  memset(r.base, 0xa5, r.maplen);
  mprotect(r.base, page, PROT_NONE);
  mprotect(r.base + page + body, page, PROT_NONE);
  r.p = at_end ? r.base + page + body - size : r.base + page;
  r.size = size;
  return r;
}
// Make everything in the mapping outside [p, p + size) that shares a page with it unreadable is
// impossible at sub-page granularity, so the opposite side is covered by the other placement.
static void freeze(Region &r) {
  size_t page = (size_t)getpagesize();
  mprotect(r.base + page, r.maplen - 2 * page, PROT_READ);
}
static void drop(Region &r) { munmap(r.base, r.maplen); }

static const char *const pads[] = {" ", "9", "\"", "e", "]", "\0", ".", "\\", ",", "[", "{", "-", "t", ":", "}", "0", "\xff",
                                   "true,", "false,", "null,", "1,", "-1,", "1.5,", "1e5,", "\"a\",", "[1],", "{},",
                                   "\"a\":1,", "true", "1", "],", "},", ":1,", "9,", "0,0,", ",1", "tru", "\"\","};
static const size_t n_pads = sizeof(pads) / sizeof(pads[0]);
static size_t g_total = 0, g_accepted = 0, g_bad = 0;

static void run_one(const std::string &raw, size_t pad_k, const uint8_t *tables_src) {
  size_t len = raw.size();
  const char *pp = pads[pad_k % n_pads];
  size_t pl = strlen(pp);
  if (pl == 0) pl = 1;                         // the "\0" pattern
  // Stage 1 with ordinary buffers.
  std::vector<uint8_t> buf(len + 64);
  memcpy(buf.data(), raw.data(), len);
  for (size_t q = 0; q < 64; q++) buf[len + q] = (uint8_t)pp[q % pl];
  std::vector<uint32_t> idx(len + SIMDJSON_STAGE1_OUT_SLACK_U32 + 8, 0xdeadbeef);
  size_t bmw = (len + 63) / 64;
  std::vector<uint64_t> bitmap(bmw + 1, 0x5a5a5a5a5a5a5a5aull);
  uint64_t extra[2] = {(uint64_t)bitmap.data(), 0};
  int64_t n = simdjson_stage1_lut(buf.data(), len, idx.data(), g_lut, extra);
  g_total++;
  if (n < 0) return;                           // Stage 2 is never called
  // Reference run of Stage 2.
  g_phase = "reference";
  std::vector<uint32_t> ridx(idx.begin(), idx.begin() + n);
  ridx.resize((size_t)n + 8, 0xdeadbeef);
  std::vector<uint64_t> rtape(2 * (size_t)n + 2, 0xa5a5a5a5a5a5a5a5ull);
  std::vector<uint8_t> rstr(3 * len + 64, 0xa5);
  int64_t ref = simdjson_stage2(buf.data(), len, ridx.data(), (size_t)n, rtape.data(), rstr.data(), extra, tables_src);
  if (ref > 0) g_accepted++;
  for (int at_end = 1; at_end >= 0; at_end--) {
    g_phase = at_end ? "end-guarded" : "start-guarded";
    Region rb = make(len + 64, at_end), ri = make(((size_t)n + 8) * 4, at_end),
           rt = make((2 * (size_t)n + 2) * 8, at_end), rs = make(3 * len + 64, at_end),
           re = make(16, at_end), rm = make((bmw + 1) * 8, at_end), rtab = make(13392, at_end);
    memcpy(rb.p, buf.data(), len + 64);
    memcpy(ri.p, idx.data(), (size_t)n * 4);
    memcpy(rm.p, bitmap.data(), (bmw + 1) * 8);
    uint64_t e[2] = {(uint64_t)rm.p, extra[1]};
    memcpy(re.p, e, 16);
    memcpy(rtab.p, tables_src, 13392);
    freeze(rb); freeze(re); freeze(rm); freeze(rtab);
    int64_t r = simdjson_stage2(rb.p, len, (uint32_t *)ri.p, (size_t)n, (uint64_t *)rt.p, rs.p,
                                (const uint64_t *)re.p, rtab.p);
    bool same = r == ref && (r <= 0 || memcmp(rt.p, rtape.data(), (size_t)r * 8) == 0);
    if (!same) {
      g_bad++;
      if (g_bad <= 20) fprintf(stderr, "DIFFERENT RESULT (%s) on %s: %lld vs reference %lld\n", g_phase,
                               g_current, (long long)r, (long long)ref);
    }
    drop(rb); drop(ri); drop(rt); drop(rs); drop(re); drop(rm); drop(rtab);
  }
}

int main(int argc, char **argv) {
  if (argc < 2 || argc > 3) { fprintf(stderr, "usage: guard_check LISTFILE [prefixes]\n"); return 2; }
  bool prefixes = argc == 3 && !strcmp(argv[2], "prefixes");
  signal(SIGSEGV, on_fault);
  signal(SIGBUS, on_fault);
  simdjson_stage1_init_lut(g_lut);
  const uint8_t *tables_src = s2_tables(true);
  std::ifstream list(argv[1]);
  std::string path;
  size_t k = 0;
  static char label[4096];
  while (std::getline(list, path)) {
    if (path.empty()) continue;
    std::ifstream f(path, std::ios::binary);
    std::string raw((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
    g_current = path.c_str();
    run_one(raw, k++, tables_src);
    if (!prefixes) continue;
    size_t maxl = raw.size() < 256 ? raw.size() : 256;
    for (size_t l = 0; l <= maxl; l++)
      for (size_t pk = 0; pk < n_pads; pk++) {
        snprintf(label, sizeof label, "%s (prefix %zu, pad pattern %zu)", path.c_str(), l, pk);
        g_current = label;
        run_one(raw.substr(0, l), pk, tables_src);
      }
  }
  printf("guard_check: %zu inputs, %zu accepted by Stage 2, %zu result differences, no fault\n", g_total, g_accepted, g_bad);
  return g_bad ? 1 : 0;
}
