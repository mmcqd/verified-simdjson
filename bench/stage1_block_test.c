#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t structurals;
    uint64_t next_state;
} stage1_block_res_t;

extern stage1_block_res_t simdjson_stage1_block(const uint8_t *buf, uint64_t state);

static int is_op(uint8_t b) {
    return b == '{' || b == '}' || b == '[' || b == ']' || b == ':' || b == ',';
}

static int is_ws(uint8_t b) {
    return b == ' ' || b == '\t' || b == '\n' || b == '\r';
}

// Byte-by-byte reference matching simdjson Stage 1 block semantics:
//   state bit 0: escaped (byte 0 is preceded by an odd run of backslashes)
//   state bit 1: in_string
//   state bit 2: prev_was_scalar
static stage1_block_res_t ref_stage1_block(const uint8_t *buf, uint64_t state) {
    int escaped = (int)(state & 1ULL);
    int in_string = (int)((state >> 1) & 1ULL);
    int prev_scalar = (int)((state >> 2) & 1ULL);
    uint64_t out = 0;

    for (int i = 0; i < 64; i++) {
        uint8_t b = buf[i];
        int cur_escaped = escaped;
        if (cur_escaped) {
            escaped = 0;
        } else if (b == '\\') {
            escaped = 1;
        }

        int real_quote = (b == '"') && !cur_escaped;
        if (in_string) {
            if (real_quote) {
                in_string = 0;
            }
            prev_scalar = 0;
        } else {
            if (real_quote) {
                out |= (1ULL << i);
                in_string = 1;
                prev_scalar = 0;
            } else if (is_op(b)) {
                out |= (1ULL << i);
                prev_scalar = 0;
            } else if (is_ws(b)) {
                prev_scalar = 0;
            } else {
                if (!prev_scalar) {
                    out |= (1ULL << i);
                }
                prev_scalar = 1;
            }
        }
    }

    stage1_block_res_t res;
    res.structurals = out;
    res.next_state = (uint64_t)escaped | ((uint64_t)in_string << 1) | ((uint64_t)prev_scalar << 2);
    return res;
}

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void check_block(const char *label, const uint8_t *buf, uint64_t state) {
    stage1_block_res_t got = simdjson_stage1_block(buf, state);
    stage1_block_res_t exp = ref_stage1_block(buf, state);
    if (got.structurals != exp.structurals || got.next_state != exp.next_state) {
        fprintf(stderr, "MISMATCH (%s) state=%llu:\n", label, (unsigned long long)state);
        fprintf(stderr, "  got: struct=0x%016llx next_state=%llu\n",
                (unsigned long long)got.structurals, (unsigned long long)got.next_state);
        fprintf(stderr, "  exp: struct=0x%016llx next_state=%llu\n",
                (unsigned long long)exp.structurals, (unsigned long long)exp.next_state);
        fprintf(stderr, "  bytes: ");
        for (int i = 0; i < 64; i++) fprintf(stderr, "%02x", buf[i]);
        fprintf(stderr, "\n");
        exit(1);
    }
}

int main(void) {
    uint8_t buf[64];

    // 1. Every single byte value 0..255 in every position & every state 0..7
    for (int val = 0; val < 256; val++) {
        memset(buf, val, 64);
        for (uint64_t st = 0; st < 8; st++) {
            check_block("uniform", buf, st);
        }
    }

    // 2. Single-byte probes against space background
    for (int val = 0; val < 256; val++) {
        memset(buf, ' ', 64);
        buf[val & 63] = (uint8_t)val;
        for (uint64_t st = 0; st < 8; st++) {
            check_block("probe", buf, st);
        }
    }

    // 3. Pathological backslash + quote stress (all-backslash, alternating, etc.)
    const uint8_t tricky_alphabet[] = {'\\', '"', '{', '}', '[', ']', ':', ',', ' ', '\t', '\n', '\r', 'a', '0', 0x00, 0xff};
    uint64_t rng = 0xfeedfacecafebeefULL;
    for (int t = 0; t < 200000; t++) {
        for (int i = 0; i < 64; i++) {
            if (t < 100000) {
                buf[i] = tricky_alphabet[splitmix64(&rng) & 15];
            } else {
                buf[i] = (uint8_t)(splitmix64(&rng) & 0xff);
            }
        }
        uint64_t st = splitmix64(&rng) & 7ULL;
        check_block(t < 100000 ? "tricky_rand" : "full_rand", buf, st);
    }

    printf("stage1_block_test PASS (uniform 256x8 + probes + 200k random stress tests)\n");
    return 0;
}
