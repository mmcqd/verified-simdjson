#include <simdjson.h>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#include "verified_simdjson.h"

static bool is_op(uint8_t b) {
    return b == '{' || b == '}' || b == '[' || b == ']' || b == ':' || b == ',';
}
static bool is_ws(uint8_t b) {
    return b == ' ' || b == '\t' || b == '\n' || b == '\r';
}

static bool ref_valid_utf8(const uint8_t *buf, size_t n) {
    size_t i = 0;
    while (i < n) {
        uint8_t b0 = buf[i];
        if (b0 <= 0x7f) {
            i += 1;
        } else if (0xc2 <= b0 && b0 <= 0xdf) {
            if (i + 1 >= n) return false;
            uint8_t b1 = buf[i + 1];
            if (!(0x80 <= b1 && b1 <= 0xbf)) return false;
            i += 2;
        } else if (b0 == 0xe0) {
            if (i + 2 >= n) return false;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2];
            if (!(0xa0 <= b1 && b1 <= 0xbf && 0x80 <= b2 && b2 <= 0xbf)) return false;
            i += 3;
        } else if ((0xe1 <= b0 && b0 <= 0xec) || (0xee <= b0 && b0 <= 0xef)) {
            if (i + 2 >= n) return false;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2];
            if (!(0x80 <= b1 && b1 <= 0xbf && 0x80 <= b2 && b2 <= 0xbf)) return false;
            i += 3;
        } else if (b0 == 0xed) {
            if (i + 2 >= n) return false;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2];
            if (!(0x80 <= b1 && b1 <= 0x9f && 0x80 <= b2 && b2 <= 0xbf)) return false;
            i += 3;
        } else if (b0 == 0xf0) {
            if (i + 3 >= n) return false;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2], b3 = buf[i + 3];
            if (!(0x90 <= b1 && b1 <= 0xbf && 0x80 <= b2 && b2 <= 0xbf && 0x80 <= b3 && b3 <= 0xbf)) return false;
            i += 4;
        } else if (0xf1 <= b0 && b0 <= 0xf3) {
            if (i + 3 >= n) return false;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2], b3 = buf[i + 3];
            if (!(0x80 <= b1 && b1 <= 0xbf && 0x80 <= b2 && b2 <= 0xbf && 0x80 <= b3 && b3 <= 0xbf)) return false;
            i += 4;
        } else if (b0 == 0xf4) {
            if (i + 3 >= n) return false;
            uint8_t b1 = buf[i + 1], b2 = buf[i + 2], b3 = buf[i + 3];
            if (!(0x80 <= b1 && b1 <= 0x8f && 0x80 <= b2 && b2 <= 0xbf && 0x80 <= b3 && b3 <= 0xbf)) return false;
            i += 4;
        } else {
            return false;
        }
    }
    return true;
}

static int64_t ref_stage1(const uint8_t *buf, size_t n, std::vector<uint32_t> &out) {
    out.clear();
    if (!ref_valid_utf8(buf, n)) return -2;
    bool escaped = false, in_string = false, prev_scalar = false;
    for (size_t i = 0; i < n; i++) {
        uint8_t b = buf[i];
        bool cur_esc = escaped;
        if (cur_esc) escaped = false;
        else if (b == '\\') escaped = true;
        bool real_q = (b == '"') && !cur_esc;
        if (in_string) {
            if (real_q) in_string = false;
            prev_scalar = false;
        } else {
            if (real_q) {
                out.push_back((uint32_t)i);
                in_string = true;
                prev_scalar = false;
            } else if (is_op(b)) {
                out.push_back((uint32_t)i);
                prev_scalar = false;
            } else if (is_ws(b)) {
                prev_scalar = false;
            } else {
                if (!prev_scalar) out.push_back((uint32_t)i);
                prev_scalar = true;
            }
        }
    }
    if (in_string) return -1;
    return (int64_t)out.size();
}

static void verify_doc(const char *label, const std::string &s) {
    const size_t slack = SIMDJSON_STAGE1_OUT_SLACK_U32;
    const size_t canary_len = 16;
    const uint32_t CANARY = 0xdeadbeefu;
    std::vector<uint32_t> got(s.size() + slack + canary_len, CANARY);
    std::vector<uint32_t> exp;
    int64_t r_got = simdjson_stage1((const uint8_t *)s.data(), s.size(), got.data());
    int64_t r_exp = ref_stage1((const uint8_t *)s.data(), s.size(), exp);
    if (r_got != r_exp) {
        std::fprintf(stderr, "FAIL (%s) len=%zu: got ret=%lld, exp ret=%lld\n",
                     label, s.size(), (long long)r_got, (long long)r_exp);
        std::exit(1);
    }
    if (r_got >= 0) {
        for (int64_t i = 0; i < r_got; i++) {
            if (got[i] != exp[i]) {
                std::fprintf(stderr, "FAIL (%s) idx[%lld]: got=%u exp=%u\n",
                             label, (long long)i, got[i], exp[i]);
                std::exit(1);
            }
        }
        // Tight slack check: nothing written past N_out + 8!
        for (size_t i = (size_t)r_got + slack; i < got.size(); i++) {
            if (got[i] != CANARY) {
                std::fprintf(stderr, "FAIL (%s) slack overflow at out[%zu] (N_out=%lld)!\n",
                             label, i, (long long)r_got);
                std::exit(1);
            }
        }
    } else {
        // Error return: nothing written past len + 8!
        for (size_t i = s.size() + slack; i < got.size(); i++) {
            if (got[i] != CANARY) {
                std::fprintf(stderr, "FAIL (%s) error slack overflow at out[%zu] (len=%zu)!\n",
                             label, i, s.size());
                std::exit(1);
            }
        }
    }
}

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

static void run_bench(const char *name, const std::string &raw, int iters) {
    verify_doc(name, raw);

    std::vector<uint32_t> out(raw.size() + 64);
    simdjson::padded_string padded(raw);
    simdjson::ondemand::parser od_parser;

    // Warmup both kernels (~20 iterations each) so M4 Pro P-core hits steady turbo
    for (int i = 0; i < 20; i++) {
        (void)simdjson_stage1((const uint8_t *)raw.data(), raw.size(), out.data());
        auto w = od_parser.iterate(padded);
        (void)w;
    }

    int64_t cnt = simdjson_stage1((const uint8_t *)raw.data(), raw.size(), out.data());

    auto t0 = std::chrono::steady_clock::now();
    volatile int64_t sink = 0;
    for (int i = 0; i < iters; i++) {
        sink += simdjson_stage1((const uint8_t *)raw.data(), raw.size(), out.data());
    }
    auto t1 = std::chrono::steady_clock::now();
    double our_s = std::chrono::duration<double>(t1 - t0).count();
    double our_gbps = (double(raw.size()) * iters / 1e9) / our_s;

    auto t2 = std::chrono::steady_clock::now();
    size_t od_ok = 0;
    for (int i = 0; i < iters; i++) {
        auto doc = od_parser.iterate(padded);
        if (doc.error()) { std::fprintf(stderr, "simdjson err\n"); std::exit(1); }
        od_ok += doc.value().is_alive() ? 1 : 0;
    }
    auto t3 = std::chrono::steady_clock::now();
    double sj_s = std::chrono::duration<double>(t3 - t2).count();
    double sj_gbps = (double(raw.size()) * iters / 1e9) / sj_s;

    std::printf("%-22s (%.2f MB, %lld structurals):\n", name, raw.size() / (1024.0 * 1024.0), (long long)cnt);
    std::printf("  ours (asm stage1):   %6.2f GB/s\n", our_gbps);
    std::printf("  simdjson 4.3.0:      %6.2f GB/s  (ratio: %.2fx, od_ok=%zu)\n",
                sj_gbps, our_gbps / sj_gbps, od_ok);
}

int main() {
    // 1. Edge cases & all tail lengths 0..140
    verify_doc("empty", "");
    verify_doc("unclosed", "\"hello");
    verify_doc("unclosed_bs", "\"hello\\");
    verify_doc("closed_bs", "\"hello\\\\\"");
    verify_doc("dense_64", std::string(64, ','));
    verify_doc("dense_128", std::string(128, ','));

    for (size_t pad = 0; pad <= 140; pad++) {
        std::string s(pad, ' ');
        verify_doc("spaces", s);
        verify_doc("spaces_tok", s + "{\"k\":\"v\\\"x\"}");
        verify_doc("spaces_unclosed", s + "\"abc");
    }

    // 2. UTF-8 torture tests at every offset 0..80 (crossing 16B & 64B boundaries)
    const std::vector<std::string> utf8_cases = {
        "\xc2\xa2",                 // valid 2B
        "\xe2\x82\xac",             // valid 3B (€)
        "\xf0\x9f\x9a\x80",         // valid 4B (🚀)
        "\xed\x9f\xbf",             // valid U+D7FF (just below surrogates)
        "\xee\x80\x80",             // valid U+E000 (just above surrogates)
        "\xf4\x8f\xbf\xbf",         // valid U+10FFFF (max codepoint)
        "\xc0\xaf",                 // invalid overlong 2B
        "\xc1\xbf",                 // invalid overlong 2B
        "\xe0\x9f\xbf",             // invalid overlong 3B
        "\xed\xa0\x80",             // invalid surrogate U+D800
        "\xed\xbf\xbf",             // invalid surrogate U+DFFF
        "\xf0\x8f\xbf\xbf",         // invalid overlong 4B
        "\xf4\x90\x80\x80",         // invalid > U+10FFFF
        "\xf5\x80\x80\x80",         // invalid > U+10FFFF
        "\x80",                     // invalid orphan continuation
        "\xc2",                     // truncated 2B at EOF
        "\xe2\x82",                 // truncated 3B at EOF
        "\xf0\x9f\x9a",             // truncated 4B at EOF
        "\xc2 ",                    // truncated 2B before ASCII
        "\xe2\x82 ",                // truncated 3B before ASCII
        "\xf0\x9f\x9a ",            // truncated 4B before ASCII
        "\xc2\xa2\x80",             // extra continuation after valid 2B
    };
    for (size_t off = 0; off <= 80; off++) {
        for (const auto &c : utf8_cases) {
            std::string s = std::string(off, 'a') + c;
            verify_doc("utf8_eof", s);
            verify_doc("utf8_mid", s + "   \"ok\"");
        }
    }

    // 3. Random differential fuzzing (5000 docs)
    uint64_t rng = 0x123456789abcdef0ULL;
    auto next_rng = [&]() {
        uint64_t z = (rng += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    };
    const char *ascii_pool = "\\\"{}[]:, \t\n\ra012";
    for (int t = 0; t < 5000; t++) {
        size_t len = next_rng() % 300;
        std::string s(len, ' ');
        for (size_t i = 0; i < len; i++) {
            if (t < 3000) s[i] = ascii_pool[next_rng() & 15];
            else s[i] = (char)(next_rng() & 0xff);
        }
        verify_doc("fuzz", s);
    }

    std::printf("ALL CORRECTNESS & UTF-8 TORTURE TESTS PASSED!\n\n");

    // 4. Head-to-head benchmarks against simdjson 4.3.0
    auto synth = make_synthetic_json(4 * 1024 * 1024);
    auto dense = make_dense_json(4 * 1024 * 1024);
    auto utf8  = make_utf8_json(4 * 1024 * 1024);

    run_bench("synthetic_4MB", synth, 100);
    run_bench("dense_4MB", dense, 100);
    run_bench("utf8_heavy_4MB", utf8, 100);
    return 0;
}
