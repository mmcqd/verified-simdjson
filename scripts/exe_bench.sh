#!/bin/sh
# Benchmark the Linux executable exe/simdjson as a whole process against programs built from
# other JSON libraries. Runs INSIDE a Linux container that has clang (see scripts/exe_bench.py).
#
#   exe_bench.sh ROOT [REPS_SMALL] [REPS_LARGE] [CPU]
#
# CPU is the -mcpu the other libraries are compiled for (default apple-m4, the machine this is
# run on). It has to be named: inside the Linux VM `-mcpu=native` resolves to `generic`, which
# costs yyjson up to 8% on number-heavy files.
#
# Every program reads the file on standard input. The competitors (bench/exe/cli_*.c*) read all
# of stdin, parse to their DOM and exit, writing nothing; exe/simdjson also writes its tape and
# strings (to /dev/null). `readonly` only reads stdin: the floor.
#
# Two more runs have a consumer for the output, a file in memory (/dev/shm):
# `verified_to_file` is exe/simdjson, and `simdjson_write_to_file` is simdjson's dom parser
# followed by writing its own tape and strings in the same layout (bench/exe/cli_simdjson_write.cpp).
# The two outputs are compared byte for byte before timing.
set -e
ROOT=$1; RS=${2:-200}; RL=${3:-15}; CPU=${4:-apple-m4}
TP=$ROOT/build/third_party
W=/tmp/exe_bench; rm -rf $W; mkdir -p $W/in; cd $W
B=$ROOT/bench/exe
FL="-O3 -mcpu=$CPU -DNDEBUG -static -I$B"
clang $FL -o readonly $B/cli_readonly.c
clang $FL -I$TP/yyjson/src -o yyjson $B/cli_yyjson.c $TP/yyjson/src/yyjson.c
clang $FL -I$TP/yyjson/src -DINSITU -o yyjson_insitu $B/cli_yyjson.c $TP/yyjson/src/yyjson.c
clang++ $FL -std=c++17 -I$TP/simdjson/singleheader -c $TP/simdjson/singleheader/simdjson.cpp -o sj.o
clang++ $FL -std=c++17 -I$TP/simdjson/singleheader -o simdjson_dom $B/cli_simdjson.cpp sj.o
clang++ $FL -std=c++17 -I$TP/simdjson/singleheader -o simdjson_write $B/cli_simdjson_write.cpp sj.o
clang++ $FL -std=c++17 -I$TP/sonic-cpp/include -o sonic $B/cli_sonic.cpp
clang -O2 -o proc_bench $B/proc_bench.c
cp $ROOT/exe/simdjson verified
cp $ROOT/build/jsonexamples/*.json in/
for f in "$ROOT"/build/heldout/zz_big_*.json; do [ -f "$f" ] && cp "$f" in/; done
echo "# $(uname -m) $(uname -r), page $(getconf PAGESIZE), $(clang --version | head -1), -mcpu=$CPU"
# every program must agree that every file parses
for f in in/*.json; do for p in verified yyjson yyjson_insitu simdjson_dom sonic; do
  ./$p < $f > /dev/null || { echo "# $p rejects $f (exit $?)"; }
done; done
# exe/simdjson and simdjson writing its tape must produce the same bytes
for f in in/*.json; do
  ./verified < $f > /dev/shm/exe_bench_a; ./simdjson_write < $f > /dev/shm/exe_bench_b
  cmp -s /dev/shm/exe_bench_a /dev/shm/exe_bench_b || echo "# OUTPUT DIFFERS from simdjson's on $f"
  echo "# output $(basename $f) $(stat -c %s /dev/shm/exe_bench_a)"
done
rm -f /dev/shm/exe_bench_a /dev/shm/exe_bench_b
./proc_bench $RS $RL in/*.json -- verified=./verified simdjson_dom=./simdjson_dom yyjson=./yyjson \
  yyjson_insitu=./yyjson_insitu sonic=./sonic readonly=./readonly verified_to_file=./verified@/dev/shm/exe_bench_out \
  simdjson_write_to_file=./simdjson_write@/dev/shm/exe_bench_out
