// sonic-cpp: read standard input, parse to a Document, exit 0 if it parsed, 1 if not.
#include "read_all.h"
#include "sonic/sonic.h"
int main() {
  size_t len;
  char *buf = read_all(64, &len);
  sonic_json::Document doc;
  doc.Parse(buf, len);
  return doc.HasParseError() ? 1 : 0;
}
