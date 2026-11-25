// Writes the 13,392-byte Stage 2 table block (`s2_tables(true)`, bench/exp2/s2_tables.h) to a
// file, for scripts/spec/TablesCheck.lean to compare with the Lean specification
// `SimdJson.Format.Stage2Tables.tableBytes`.
//
//   clang++ -std=c++20 -Ibench/exp2 scripts/spec/tables_dump.cpp -o build/tapespec/tables_dump
//   build/tapespec/tables_dump build/tapespec/tables.bin
#include "s2_tables.h"
#include <cstdio>

int main(int argc, char **argv) {
  if (argc != 2) { fprintf(stderr, "usage: tables_dump OUTFILE\n"); return 2; }
  FILE *f = fopen(argv[1], "wb");
  if (!f) { perror(argv[1]); return 1; }
  size_t n = fwrite(s2_tables(true), 1, 13392, f);
  fclose(f);
  return n == 13392 ? 0 : 1;
}
