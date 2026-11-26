// Shared by the competitor programs of the executable benchmark: read all of standard input
// into one buffer with `pad` spare bytes after it. One read if stdin is a regular file.
#ifndef EXE_BENCH_READ_ALL_H
#define EXE_BENCH_READ_ALL_H
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static inline char *read_all(size_t pad, size_t *len_out) {
  struct stat st;
  size_t cap = (fstat(0, &st) == 0 && S_ISREG(st.st_mode) && st.st_size > 0) ? (size_t)st.st_size + 1 : (1u << 20);
  char *buf = (char *)malloc(cap + pad);
  size_t len = 0;
  if (!buf) _exit(3);
  for (;;) {
    if (len == cap) {
      cap *= 2;
      buf = (char *)realloc(buf, cap + pad);
      if (!buf) _exit(3);
    }
    ssize_t n = read(0, buf + len, cap - len);
    if (n < 0) _exit(3);
    if (n == 0) break;
    len += (size_t)n;
  }
  memset(buf + len, 0, pad);
  *len_out = len;
  return buf;
}
#endif
