#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

extern uint64_t simdjson_prefix_xor(uint64_t quote_mask);

static uint64_t ref_prefix_xor(uint64_t m) {
    uint64_t out = 0;
    uint64_t acc = 0;
    for (int i = 0; i < 64; i++) {
        acc ^= (m >> i) & 1ULL;
        out |= (acc << i);
    }
    return out;
}

static uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

int main(void) {
    uint64_t state = 0x123456789abcdef0ULL;
    for (int i = 0; i < 100000; i++) {
        uint64_t x = splitmix64(&state);
        uint64_t got = simdjson_prefix_xor(x);
        uint64_t exp = ref_prefix_xor(x);
        if (got != exp) {
            fprintf(stderr, "MISMATCH on 0x%016llx: got 0x%016llx, exp 0x%016llx\n",
                    (unsigned long long)x, (unsigned long long)got, (unsigned long long)exp);
            return 1;
        }
    }

    // Quick throughput sanity check
    const int N = 100000000;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    volatile uint64_t sink = 0;
    uint64_t acc = 0xdeadbeefcafebabeULL;
    for (int i = 0; i < N; i++) {
        acc = simdjson_prefix_xor(acc ^ (uint64_t)i);
    }
    sink = acc;
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double secs = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    printf("smoke_bench PASS (100k random tests). %d dependent PMULL calls in %.3fs (%.2f ns/call, sink=0x%llx)\n",
           N, secs, (secs * 1e9) / N, (unsigned long long)sink);
    return 0;
}
