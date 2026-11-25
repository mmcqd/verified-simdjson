// Interleaved A/B timing of stage1x + k3 variants (see scripts/exp2/ab.sh).
#include "s2_tables.h"
#include "verified_simdjson.h"
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

typedef int64_t (*s1_fn)(const uint8_t *, size_t, uint32_t *, const uint32_t *, uint64_t *);
typedef int64_t (*s2_fn)(const uint8_t *, size_t, uint32_t *, size_t, uint64_t *, uint8_t *, const uint64_t *,
                         const uint8_t *);
#define V(n) extern "C" int64_t ab_s1x_##n(const uint8_t *, size_t, uint32_t *, const uint32_t *, uint64_t *); \
             extern "C" int64_t ab_k3_##n(const uint8_t *, size_t, uint32_t *, size_t, uint64_t *, uint8_t *, \
                                          const uint64_t *, const uint8_t *);
#include "variants.inc"
#undef V
struct Var { const char *name; s1_fn s1; s2_fn s2; };
static Var vars[] = {
#define V(n) {#n, ab_s1x_##n, ab_k3_##n},
#include "variants.inc"
#undef V
};
static const size_t NV = sizeof(vars) / sizeof(vars[0]);

static uint64_t fnv(const void *p, size_t n) {
  uint64_t h = 1469598103934665603ull;
  const uint8_t *b = (const uint8_t *)p;
  for (size_t i = 0; i < n; i++) h = (h ^ b[i]) * 1099511628211ull;
  return h;
}

int main(int argc, char **argv) {
  static uint32_t lut[SIMDJSON_STAGE1_LUT_U32_COUNT];
  simdjson_stage1_init_lut(lut);
  const uint8_t *tables = s2_tables(true);
  bool s1only = getenv("AB_S1ONLY") != nullptr;
  std::vector<std::string> files;
  for (int i = 1; i < argc; i++) files.push_back(argv[i]);
  if (files.empty())
    files = {"build/jsonexamples/canada.json", "build/jsonexamples/citm_catalog.json",
             "build/jsonexamples/github_events.json", "build/jsonexamples/gsoc-2018.json",
             "build/jsonexamples/marine_ik.json", "build/jsonexamples/mesh.json",
             "build/jsonexamples/numbers.json", "build/jsonexamples/random.json",
             "build/jsonexamples/twitter.json", "build/jsonexamples/update-center.json",
             "build/heldout/twitterescaped.json", "build/heldout/mesh_pretty.json",
             "build/heldout/semanticscholar-corpus.json", "build/heldout/zz_big_twitter64M.json",
             "build/diag/flt_fixed_1_6.json", "build/diag/int_fixed8.json"};
  volatile uint64_t spin = 0;
  for (int i = 0; i < 100000000; i++) spin = spin + i;
  printf("%-22s", "file");
  for (size_t v = 0; v < NV; v++) printf(" | %-12.12s s1x    s2   tot", vars[v].name);
  printf("\n");
  std::vector<double> geo(NV, 0.0);
  int nfiles = 0;
  for (auto &f : files) {
    std::ifstream in(f, std::ios::binary);
    std::string raw((std::istreambuf_iterator<char>(in)), {});
    size_t len = raw.size();
    if (!len) { printf("%s: empty\n", f.c_str()); continue; }
    std::vector<uint8_t> buf(len + 64, 0);
    memcpy(buf.data(), raw.data(), len);
    std::vector<uint32_t> idx(len + 64, 0);
    std::vector<uint64_t> bsmask(len / 64 + 4, 0), tape(2 * len + 64, 0);
    std::vector<uint8_t> strbuf(3 * len + 64, 0);
    std::vector<std::vector<double>> t1(NV), t2(NV);
    uint64_t ref = 0;
    bool ok = true;
    double budget = len > 10000000 ? 2.5 : 0.7;   // seconds per variant
    auto start = std::chrono::steady_clock::now();
    for (int r = 0;; r++) {
      for (size_t k = 0; k < NV; k++) {
        size_t v = (k + r) % NV;
        using clk = std::chrono::steady_clock;
        uint64_t extra[2] = {(uint64_t)bsmask.data(), 0};
        auto a1 = clk::now();
        int64_t n1 = vars[v].s1(buf.data(), len, idx.data(), lut, extra);
        auto a2 = clk::now();
        int64_t nw = n1 > 0 ? (s1only ? 1 : vars[v].s2(buf.data(), len, idx.data(), (size_t)n1, tape.data(),
                                                       strbuf.data(), extra, tables)) : -1;
        if (s1only && r == 0) { tape[0] = 0; printf("[%s n=%lld] ", vars[v].name, (long long)n1); }
        auto a3 = clk::now();
        if (nw <= 0) { ok = false; break; }
        if (r == 0) {
          uint64_t h = fnv(tape.data(), (size_t)nw * 8) ^ (uint64_t)nw;
          if (k == 0) ref = h; else if (h != ref) ok = false;
        }
        if (r >= 2) {
          t1[v].push_back(std::chrono::duration<double>(a2 - a1).count());
          t2[v].push_back(std::chrono::duration<double>(a3 - a2).count());
        }
      }
      if (!ok) break;
      double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
      if (r >= 12 && el > budget * NV) break;
    }
    const char *base = strrchr(f.c_str(), '/');
    printf("%-22.22s", base ? base + 1 : f.c_str());
    if (!ok) { printf(" | FAILED or tape mismatch\n"); continue; }
    auto med = [](std::vector<double> &v) { std::sort(v.begin(), v.end()); return v[v.size() / 2]; };
    double tot0 = 0;
    for (size_t v = 0; v < NV; v++) {
      double m1 = med(t1[v]), m2 = med(t2[v]);
      // total = median of per-round sums
      std::vector<double> s(t1[v].size());
      for (size_t i = 0; i < s.size(); i++) s[i] = 0;
      double tot = m1 + m2;
      if (v == 0) tot0 = tot;
      geo[v] += std::log(len / (tot * 1e9));
      printf(" | %+6.1f%% %5.2f %5.2f %5.2f", 100 * (tot0 / tot - 1), len / (m1 * 1e9), len / (m2 * 1e9),
             len / (tot * 1e9));
    }
    nfiles++;
    printf("\n");
    fflush(stdout);
  }
  printf("%-22s", "geomean tot GB/s");
  for (size_t v = 0; v < NV; v++)
    printf(" | %+6.1f%%             %5.2f", 100 * (std::exp((geo[v] - geo[0]) / nfiles) - 1), std::exp(geo[v] / nfiles));
  printf("\n");
}
