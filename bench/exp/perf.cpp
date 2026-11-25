// Experimental perf harness: times several Stage 1 kernels on the same inputs.
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include "verified_simdjson.h"

extern "C" {
typedef int64_t (*kernel_fn)(const uint8_t *, size_t, uint32_t *, const uint32_t *);
#define K(n) int64_t n(const uint8_t *, size_t, uint32_t *, const uint32_t *);
#include "kernels.inc"
#undef K
}
struct Kern { const char *name; kernel_fn fn; bool check; };
static Kern kernels[] = {
#define K(n) {#n, n, true},
#include "kernels.inc"
#undef K
};

static std::string make_synthetic_json(size_t target_bytes) {
    std::string out = "{\"records\":[\n";
    size_t i = 0;
    while (out.size() < target_bytes) {
        if (i > 0) out += ",\n";
        out += "  {\"id\":" + std::to_string(1000000 + i)
             + ",\"user\":\"alice_dev_" + std::to_string(i % 997)
             + "\",\"text\":\"hello \\\"world\\\" from apple m4 pro! \\n item #" + std::to_string(i)
             + "\",\"active\":" + ((i & 1) ? "true" : "false")
             + ",\"score\":" + std::to_string(i % 100) + "." + std::to_string((i * 37) % 1000)
             + ",\"tags\":[\"lean4\",\"arm64\",\"simd\",\"json\"],\"meta\":null}";
        i++;
    }
    out += "\n]}\n";
    return out;
}
static std::string make_dense_json(size_t target_bytes) {
    std::string out = "[";
    while (out.size() < target_bytes) {
        if (out.size() > 1) out += ",";
        out += "[1,2,3,4,5,6,7,8,9,0,true,false,null,{\"a\":1,\"b\":2}]";
    }
    out += "]";
    return out;
}
static std::string make_utf8_json(size_t target_bytes) {
    std::string out = "{\"items\":[";
    size_t i = 0;
    while (out.size() < target_bytes) {
        if (i > 0) out += ",";
        out += "{\"msg\":\"héllo 世界 🚀 café naïve 日本語テスト #" + std::to_string(i) + "\"}";
        i++;
    }
    out += "]}";
    return out;
}
// No escapes at all, long-ish strings and numbers (twitter-like shape).
static std::string make_plain_json(size_t target_bytes) {
    std::string out = "[";
    size_t i = 0;
    while (out.size() < target_bytes) {
        if (i > 0) out += ",";
        out += "{\"created_at\":\"Mon Nov 23 00:14:56 +0000 2026\",\"id\":" + std::to_string(505874924095815681ULL + i)
             + ",\"text\":\"just a plain status update with no escapes at all, number " + std::to_string(i)
             + "\",\"retweet_count\":" + std::to_string(i % 1000) + ",\"favorited\":false,\"lang\":\"en\"}";
        i++;
    }
    out += "]";
    return out;
}

static uint32_t g_lut[SIMDJSON_STAGE1_LUT_U32_COUNT];

static double time_kernel(kernel_fn fn, const std::string &raw, uint32_t *out, int iters, int reps) {
    double best = 1e30;
    volatile int64_t sink = 0;
    for (int r = 0; r < reps; r++) {
        auto t0 = std::chrono::steady_clock::now();
        for (int i = 0; i < iters; i++) sink += fn((const uint8_t *)raw.data(), raw.size(), out, g_lut);
        auto t1 = std::chrono::steady_clock::now();
        double s = std::chrono::duration<double>(t1 - t0).count();
        if (s < best) best = s;
    }
    return (double(raw.size()) * iters / 1e9) / best;
}

int main(int argc, char **argv) {
    simdjson_stage1_init_lut(g_lut);
    size_t nk = sizeof(kernels) / sizeof(kernels[0]);
    struct W { const char *name; std::string data; };
    std::vector<W> ws;
    ws.push_back({"synthetic", make_synthetic_json(4 << 20)});
    ws.push_back({"dense", make_dense_json(4 << 20)});
    ws.push_back({"utf8", make_utf8_json(4 << 20)});
    ws.push_back({"plain", make_plain_json(4 << 20)});
    std::printf("%-18s", "kernel");
    for (auto &w : ws) std::printf(" %10s", w.name);
    std::printf("   (GB/s, best of reps)\n");
    std::vector<std::vector<uint32_t>> ref(ws.size());
    std::vector<int64_t> refn(ws.size());
    for (size_t k = 0; k < nk; k++) {
        std::printf("%-18s", kernels[k].name);
        for (size_t wi = 0; wi < ws.size(); wi++) {
            auto &raw = ws[wi].data;
            std::vector<uint32_t> out(raw.size() + 64);
            int64_t n = kernels[k].fn((const uint8_t *)raw.data(), raw.size(), out.data(), g_lut);
            const char *flag = "";
            if (k == 0) { refn[wi] = n; ref[wi].assign(out.begin(), out.begin() + (n > 0 ? n : 0)); }
            else if (n != refn[wi] || (n > 0 && std::memcmp(out.data(), ref[wi].data(), n * 4) != 0)) flag = "!";
            for (int i = 0; i < 10; i++) kernels[k].fn((const uint8_t *)raw.data(), raw.size(), out.data(), g_lut);
            double g = time_kernel(kernels[k].fn, raw, out.data(), 20, 9);
            std::printf(" %9.2f%s", g, flag);
        }
        std::printf("\n");
    }
    return 0;
}
