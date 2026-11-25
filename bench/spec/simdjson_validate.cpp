// Accept/reject oracle for the Stage 2 spec tests: upstream simdjson's DOM parser.
//   simdjson_validate LISTFILE   -> one line per path: "A" or "R <error>"
#include <simdjson.h>
#include <fstream>
#include <iostream>
#include <string>
int main(int argc, char **argv) {
  if (argc < 2) return 2;
  std::ifstream list(argv[1]);
  std::string path;
  simdjson::dom::parser parser;
  while (std::getline(list, path)) {
    if (path.empty()) continue;
    simdjson::padded_string json;
    auto lerr = simdjson::padded_string::load(path).get(json);
    if (lerr) { std::cout << "E load\n"; continue; }
    simdjson::dom::element doc;
    auto err = parser.parse(json).get(doc);
    if (err) std::cout << "R " << simdjson::error_message(err) << "\n";
    else std::cout << "A\n";
  }
  return 0;
}
