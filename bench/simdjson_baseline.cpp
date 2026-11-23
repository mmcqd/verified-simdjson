#include <simdjson.h>
#include <chrono>
#include <cstdio>
#include <string>
#include <vector>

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

int main() {
    auto raw = make_synthetic_json(4 * 1024 * 1024); // ~4 MB
    simdjson::padded_string padded(raw);
    simdjson::dom::parser dom_parser;
    simdjson::ondemand::parser od_parser;

    const int iters = 50;

    // Warmup
    auto doc0 = dom_parser.parse(padded);
    (void)doc0;

    auto t0 = std::chrono::steady_clock::now();
    for (int i = 0; i < iters; i++) {
        auto doc = dom_parser.parse(padded);
        if (doc.error()) { std::fprintf(stderr, "dom error\n"); return 1; }
    }
    auto t1 = std::chrono::steady_clock::now();
    double dom_s = std::chrono::duration<double>(t1 - t0).count();
    double dom_gbps = (double(raw.size()) * iters / 1e9) / dom_s;

    // On-Demand iterate (exercises Stage 1 + lightweight Stage 2)
    auto t2 = std::chrono::steady_clock::now();
    size_t count = 0;
    for (int i = 0; i < iters; i++) {
        auto doc = od_parser.iterate(padded);
        if (doc.error()) { std::fprintf(stderr, "od error\n"); return 1; }
        count += doc.value().is_alive() ? 1 : 0;
    }
    auto t3 = std::chrono::steady_clock::now();
    double od_s = std::chrono::duration<double>(t3 - t2).count();
    double od_gbps = (double(raw.size()) * iters / 1e9) / od_s;

    std::printf("simdjson %s (%s) on %.2f MB JSON:\n",
                SIMDJSON_VERSION, simdjson::get_active_implementation()->name().c_str(),
                raw.size() / (1024.0 * 1024.0));
    std::printf("  DOM (Stage 1 + Stage 2):     %.2f GB/s\n", dom_gbps);
    std::printf("  On-Demand iterate (Stage 1): %.2f GB/s (count=%zu)\n", od_gbps, count);
    return 0;
}
