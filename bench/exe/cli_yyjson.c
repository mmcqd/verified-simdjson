// yyjson: read standard input, build the document, exit 0 if it parsed, 1 if not.
// -DINSITU: YYJSON_READ_INSITU (strings unescaped in place in the input buffer).
#include "read_all.h"
#include "yyjson.h"
int main(void) {
  size_t len;
  char *buf = read_all(YYJSON_PADDING_SIZE, &len);
#ifdef INSITU
  yyjson_doc *doc = yyjson_read_opts(buf, len, YYJSON_READ_INSITU, NULL, NULL);
#else
  yyjson_doc *doc = yyjson_read_opts(buf, len, 0, NULL, NULL);
#endif
  return doc ? 0 : 1;
}
