// simdjson dom::parser: read standard input, parse to the DOM tape, exit 0 if it parsed, 1 if not.
#include "read_all.h"
#include "simdjson.h"
int main() {
  size_t len;
  char *buf = read_all(simdjson::SIMDJSON_PADDING, &len);
  simdjson::dom::parser parser;
  simdjson::dom::element doc;
  auto error = parser.parse(reinterpret_cast<const uint8_t *>(buf), len, false).get(doc);
  return error ? 1 : 0;
}
