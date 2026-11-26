// Probe (Linux): does interleaving two memory streams that sit on different page sizes cost
// anything, independent of the JSON kernels?
//
//   store_mix
//
// Stream a is 8-byte words written or read in order (like the tape); stream b is 16 bytes at a
// time, advancing 9 bytes (like the string buffer). Each stream is on 4 KB pages (S) or on
// transparent huge pages, 2 MiB (H). Output: ns per iteration for each kind of loop and each
// assignment of page sizes.
#define _GNU_SOURCE
#include <arm_neon.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

static uint8_t *block(size_t bytes, int huge) {
  const size_t A = (size_t)2 << 20;
  size_t total = ((bytes + A - 1) & ~(A - 1)) + A;
  uint8_t *m = mmap(NULL, total, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (m == MAP_FAILED) exit(3);
  madvise(m, total, huge ? MADV_HUGEPAGE : MADV_NOHUGEPAGE);
  memset(m, 1, total);
  return (uint8_t *)(((uintptr_t)m + A - 1) & ~(uintptr_t)(A - 1));
}
static double now_ns(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e9 + t.tv_nsec;
}
#define N 100000
__attribute__((noinline)) static uint64_t store_store(uint64_t *a, uint8_t *b, const uint8_t *src) {
  size_t j = 0;
  for (size_t i = 0; i < N; i++) {
    vst1q_u8(b + j, vld1q_u8(src + j));
    a[i] = j;
    j += 9;
  }
  return j;
}
__attribute__((noinline)) static uint64_t load_load(uint64_t *a, uint8_t *b, const uint8_t *src) {
  size_t j = 0;
  uint64_t s = 0;
  (void)src;
  for (size_t i = 0; i < N; i++) {
    s += a[i] + vgetq_lane_u64(vreinterpretq_u64_u8(vld1q_u8(b + j)), 0);
    j += 9;
  }
  return s;
}
__attribute__((noinline)) static uint64_t store_load(uint64_t *a, uint8_t *b, const uint8_t *src) {
  size_t j = 0;
  uint64_t s = 0;
  (void)src;
  for (size_t i = 0; i < N; i++) {
    s += vgetq_lane_u64(vreinterpretq_u64_u8(vld1q_u8(b + j)), 0);
    a[i] = j;
    j += 9;
  }
  return s;
}
static int cmp(const void *x, const void *y) {
  double a = *(const double *)x, b = *(const double *)y;
  return a < b ? -1 : a > b;
}
int main(void) {
  uint8_t *A[2], *B[2], *src = block(9 * N + 64, 1);
  for (int h = 0; h < 2; h++) A[h] = block(8 * N, h), B[h] = block(9 * N + 64, h);
  uint64_t (*fn[3])(uint64_t *, uint8_t *, const uint8_t *) = {store_store, load_load, store_load};
  const char *fname[3] = {"store a, store b", "load a, load b  ", "store a, load b "};
  volatile uint64_t sink = 0;
  printf("ns per iteration        a:S b:S   a:H b:S   a:S b:H   a:H b:H\n");
  for (int f = 0; f < 3; f++) {
    double t[4][41];
    for (int r = 0; r < 41; r++)
      for (int k = 0; k < 4; k++) {
        int c = (k + r) % 4;
        double t0 = now_ns();
        sink += fn[f]((uint64_t *)A[c & 1], B[c >> 1], src);
        t[c][r] = (now_ns() - t0) / N;
      }
    printf("%s    ", fname[f]);
    for (int c = 0; c < 4; c++) {
      qsort(t[c], 41, sizeof(double), cmp);
      printf("  %7.3f", t[c][20]);
    }
    printf("\n");
  }
  return 0;
}
