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
            if (real_q) {
                out.push_back((uint32_t)i);   // closing quotes are indexed too
                in_string = false;
            }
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

    // 2b. Stress tests for 64B boundaries, <4-block ring drains, Mode 0/1/2 switches, and bidir8
    // Lengths 0..320 across Mode 0 (ASCII/dense), Mode 1 (backslash), Mode 2 (UTF-8 sparse & dense)
    for (size_t len = 0; len <= 320; len++) {
        // Pure Mode 0 dense (every byte structural)
        verify_doc("len_dense_m0", std::string(len, ','));
        // Pure Mode 0 sparse
        std::string m0_sparse(len, ' ');
        for (size_t i = 0; i < len; i += 7) m0_sparse[i] = (i % 14 == 0) ? '{' : 'x';
        verify_doc("len_sparse_m0", m0_sparse);
        // Mode 1 (backslash at byte 0)
        if (len > 0) {
            std::string m1_s = m0_sparse;
            m1_s[0] = '\\';
            verify_doc("len_m1_b0", m1_s);
            std::string m1_d(len, ',');
            m1_d[0] = '\\';
            verify_doc("len_m1_dense", m1_d);
        }
        // Mode 2 (valid 2B UTF-8 "\xc2\xa2" at byte 0, sparse <=8 and dense >8)
        if (len >= 2) {
            std::string m2_s(len, ' ');
            m2_s[0] = '\xc2'; m2_s[1] = '\xa2';
            for (size_t i = 8; i < len; i += 19) m2_s[i] = ',';
            verify_doc("len_m2_sparse", m2_s);
            std::string m2_d(len, ',');
            m2_d[0] = '\xc2'; m2_d[1] = '\xa2';
            verify_doc("len_m2_dense", m2_d);
        }
    }

    // Mode 0 -> Mode 1 switches at every block boundary (blocks 0..6 and tail),
    // including backslash runs straddling 64B boundaries before '"'
    for (size_t blk = 0; blk <= 6; blk++) {
        for (size_t tail : {0ul, 1ul, 17ul, 63ul}) {
            size_t total = (blk + 1) * 64 + tail;
            for (size_t pos : {blk * 64, blk * 64 + 31, blk * 64 + 63}) {
                for (int nbs = 1; nbs <= 4; nbs++) {
                    std::string s(total, ' ');
                    // Put some Mode 0 structurals before switch
                    for (size_t i = 0; i < blk * 64; i += 13) s[i] = ',';
                    if (pos >= (size_t)nbs && pos + 1 < total) {
                        s[pos - nbs] = '"';
                        for (int k = 0; k < nbs; k++) s[pos - nbs + 1 + k] = '\\';
                        if (pos + 1 < total) s[pos + 1] = '"';
                        if (pos + 5 < total) s[pos + 5] = '"';
                    }
                    verify_doc("m0_to_m1_bsrun", s);
                }
            }
        }
    }

    // Mode 0 -> Mode 2 switches at every block boundary (valid & invalid UTF-8 crossing 64B)
    for (size_t blk = 0; blk <= 6; blk++) {
        for (size_t delta : {0ul, 1ul, 61ul, 62ul, 63ul}) {
            size_t off = blk * 64 + delta;
            for (const auto &c : utf8_cases) {
                std::string prefix(off, ' ');
                for (size_t i = 0; i < off; i += 9) prefix[i] = ',';
                verify_doc("m0_to_m2_eof", prefix + c);
                verify_doc("m0_to_m2_tail", prefix + c + std::string(70, ' ') + "{\"k\":1}");
                verify_doc("m0_to_m2_dense", prefix + c + std::string(130, ','));
            }
        }
    }

    // Mode 2 -> Mode 1 switches at every (k1 < k2) block pair, including:
    // - valid UTF-8 before/crossing/after the switch
    // - invalid UTF-8 before, on, or after the switch block
    // - truncated UTF-8 at end of k2-1 followed by backslash in k2
    // - Mode 1 ASCII blocks -> second UTF-8 block (testing v11=#64 <-> #0x0d restore!)
    for (size_t k1 = 0; k1 <= 5; k1++) {
        for (size_t k2 = k1 + 1; k2 <= 6; k2++) {
            for (size_t tail : {0ul, 5ul, 63ul}) {
                size_t total = (k2 + 2) * 64 + tail;
                // Case A: valid UTF-8 in k1, backslash in k2, ASCII in k2+1
                {
                    std::string s(total, ' ');
                    s[k1 * 64 + 2] = '\xc2'; s[k1 * 64 + 3] = '\xa2';
                    s[k2 * 64 + 1] = '"'; s[k2 * 64 + 2] = '\\'; s[k2 * 64 + 3] = '"'; s[k2 * 64 + 4] = '"';
                    verify_doc("m2_to_m1_valid", s);
                }
                // Case B: valid 3B UTF-8 straddling boundary into k2 (byte 62,63 of k2-1 -> byte 0 of k2) + backslash in k2
                {
                    std::string s(total, ' ');
                    s[k1 * 64] = '\xc2'; s[k1 * 64 + 1] = '\xa2';
                    size_t bnd = k2 * 64;
                    s[bnd - 2] = '\xe2'; s[bnd - 1] = '\x82'; s[bnd] = '\xac';
                    s[bnd + 5] = '\\';
                    verify_doc("m2_to_m1_cross_valid", s);
                }
                // Case C: truncated UTF-8 at byte 63 of k2-1 + backslash in k2 (MUST return -2!)
                {
                    std::string s(total, ' ');
                    s[k1 * 64] = '\xc2'; s[k1 * 64 + 1] = '\xa2';
                    s[k2 * 64 - 1] = '\xc2';
                    s[k2 * 64 + 5] = '\\';
                    verify_doc("m2_to_m1_cross_trunc", s);
                }
                // Case D: invalid UTF-8 in k1 (before switch) + backslash in k2 (MUST preserve error -2!)
                {
                    std::string s(total, ' ');
                    s[k1 * 64 + 4] = '\xed'; s[k1 * 64 + 5] = '\xa0'; s[k1 * 64 + 6] = '\x80';
                    s[k2 * 64 + 4] = '\\';
                    verify_doc("m2_to_m1_err_before", s);
                }
                // Case E: valid UTF-8 in k1, backslash + invalid UTF-8 in k2
                {
                    std::string s(total, ' ');
                    s[k1 * 64] = '\xc2'; s[k1 * 64 + 1] = '\xa2';
                    s[k2 * 64 + 1] = '\\';
                    s[k2 * 64 + 10] = '\xf4'; s[k2 * 64 + 11] = '\x90'; s[k2 * 64 + 12] = '\x80'; s[k2 * 64 + 13] = '\x80';
                    verify_doc("m2_to_m1_err_on", s);
                }
                // Case F: Mode 2 -> Mode 1 -> ASCII block -> UTF-8 block -> ASCII block -> truncated UTF-8 at EOF
                {
                    std::string s(total + 192, ' ');
                    s[k1 * 64] = '\xc2'; s[k1 * 64 + 1] = '\xa2';
                    s[k2 * 64] = '\\';
                    // k2+1 is pure ASCII with structurals
                    for (size_t j = 0; j < 64; j += 5) s[(k2 + 1) * 64 + j] = ',';
                    // k2+2 has valid UTF-8 + dense structurals
                    s[(k2 + 2) * 64] = '\xf0'; s[(k2 + 2) * 64 + 1] = '\x9f'; s[(k2 + 2) * 64 + 2] = '\x9a'; s[(k2 + 2) * 64 + 3] = '\x80';
                    for (size_t j = 4; j < 64; j++) s[(k2 + 2) * 64 + j] = ',';
                    verify_doc("m2_to_m1_roundtrip_ok", s);
                    // Now append truncated 2B lead at very end
                    s.push_back('\xc2');
                    verify_doc("m2_to_m1_roundtrip_trunc", s);
                }
            }
        }
    }

    // Mode 2 bidir8 boundary: exact structural counts 0..16, 32, 62 inside a UTF-8 block
    for (int cnt = 0; cnt <= 16; cnt++) {
        // Test with 1..5 blocks total (ring empty, partly full, full)
        for (size_t pre_blks = 0; pre_blks <= 4; pre_blks++) {
            std::string s(pre_blks * 64 + 64, ' ');
            size_t base = pre_blks * 64;
            // Put valid 2B UTF-8 at bytes 0..1 of the target block (not a structural inside quotes)
            s[0] = '"'; s[1] = '\xc2'; s[2] = '\xa2'; s[3] = '"';
            // Actually place UTF-8 inside a string in block 0, and target block has exact `cnt` commas
            if (pre_blks > 0) {
                for (int k = 0; k < cnt; k++) s[base + (k * 3) % 64] = ',';
                verify_doc("bidir8_spread", s);
                std::string s_lo = std::string(pre_blks * 64, ' ') + std::string(64, ' ');
                s_lo[0] = '"'; s_lo[1] = '\xc2'; s_lo[2] = '\xa2'; s_lo[3] = '"';
                for (int k = 0; k < cnt; k++) s_lo[base + k] = ',';
                verify_doc("bidir8_low", s_lo);
                std::string s_hi = std::string(pre_blks * 64, ' ') + std::string(64, ' ');
                s_hi[0] = '"'; s_hi[1] = '\xc2'; s_hi[2] = '\xa2'; s_hi[3] = '"';
                for (int k = 0; k < cnt; k++) s_hi[base + 63 - k] = ',';
                verify_doc("bidir8_high", s_hi);
            }
        }
    }

    // Unclosed string + invalid UTF-8 error precedence (must return -2, never -1)
    for (size_t pre = 0; pre <= 300; pre += 37) {
        verify_doc("err_prec_m2", std::string(pre, ' ') + "\"\xc2\xa2\x80");
        verify_doc("err_prec_m1", std::string(pre, ' ') + "\"\\x\x80");
        verify_doc("err_prec_trunc_eof", std::string(pre, ' ') + "\"\xc2");
        verify_doc("err_prec_m1_trunc_eof", std::string(pre, ' ') + "\"\\\xc2");
    }

    // 3. Random differential fuzzing (10000 docs, up to 600 bytes)
    uint64_t rng = 0x123456789abcdef0ULL;
    auto next_rng = [&]() {
        uint64_t z = (rng += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    };
    const char *ascii_pool = "\\\"{}[]:, \t\n\ra012";
    const char *nobs_pool  = "\"\"{}[]:, \t\n\ra012";
    const char *valid_u8[] = {"\xc2\xa2", "\xe2\x82\xac", "\xf0\x9f\x9a\x80"};
    for (int t = 0; t < 10000; t++) {
        size_t len = next_rng() % 600;
        std::string s;
        s.reserve(len + 4);
        if (t < 3000) {
            s.resize(len);
            for (size_t i = 0; i < len; i++) s[i] = ascii_pool[next_rng() & 15];
        } else if (t < 6000) {
            // Valid UTF-8 + occasional backslashes + mode switches!
            bool allow_bs = (t >= 4500);
            while (s.size() < len) {
                uint64_t r = next_rng();
                if ((r & 7) == 0 && s.size() + 4 <= len) {
                    s += valid_u8[(r >> 3) % 3];
                } else {
                    s.push_back((allow_bs ? ascii_pool : nobs_pool)[(r >> 3) & 15]);
                }
            }
        } else {
            s.resize(len);
            for (size_t i = 0; i < len; i++) s[i] = (char)(next_rng() & 0xff);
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
