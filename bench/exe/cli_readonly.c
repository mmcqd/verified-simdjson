// Floor: read standard input and exit. What any stdin-reading parser must pay.
#include "read_all.h"
int main(void) {
  size_t len;
  char *buf = read_all(64, &len);
  return buf[len ? len - 1 : 0] == 1 ? 9 : 0;
}
