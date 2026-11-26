#!/bin/sh
# EXPERIMENT: what writing only the used part of the string buffer would be worth. Runs INSIDE a
# Linux container that has clang, after `python3 scripts/exp_exe_trim.py` on the host.
#
#   exp_exe_trim_bench.sh ROOT [REPS_SMALL] [REPS_LARGE] [CPU]
#
# Programs (stdin = the file; "@file" = standard output to a file in memory, /dev/shm; otherwise
# to /dev/null):
#   verified, verified@file   exe/simdjson: writes the tape and the whole string buffer
#   trim, trim@file           build/exe/simdjson_trim (not verified): the tape and the used strings
#   simdjson_write@file       simdjson dom, writing the same tape and used strings
#   simdjson_dom, yyjson_insitu   parse and exit, no output (as in exe_bench.sh)
set -e
ROOT=$1; RS=${2:-100}; RL=${3:-15}; CPU=${4:-apple-m4}
TP=$ROOT/build/third_party
W=/tmp/exe_trim; rm -rf $W; mkdir -p $W/in; cd $W
B=$ROOT/bench/exe
FL="-O3 -mcpu=$CPU -DNDEBUG -static -I$B"
clang $FL -I$TP/yyjson/src -DINSITU -o yyjson_insitu $B/cli_yyjson.c $TP/yyjson/src/yyjson.c
clang++ $FL -std=c++17 -I$TP/simdjson/singleheader -c $TP/simdjson/singleheader/simdjson.cpp -o sj.o
clang++ $FL -std=c++17 -I$TP/simdjson/singleheader -o simdjson_dom $B/cli_simdjson.cpp sj.o
clang++ $FL -std=c++17 -I$TP/simdjson/singleheader -o simdjson_write $B/cli_simdjson_write.cpp sj.o
clang -O2 -o proc_bench $B/proc_bench.c
cp $ROOT/exe/simdjson verified
cp $ROOT/build/exe/simdjson_trim trim
cp $ROOT/build/jsonexamples/*.json in/
for f in "$ROOT"/build/heldout/zz_big_*.json; do [ -f "$f" ] && cp "$f" in/; done
echo "# $(uname -m) $(uname -r), page $(getconf PAGESIZE), $(clang --version | head -1), -mcpu=$CPU"
# the three outputs: sizes, and that they are the same tape and strings
O=/dev/shm/exe_trim
for f in in/*.json; do
  ./verified < $f > $O.full; ./trim < $f > $O.trim; ./simdjson_write < $f > $O.sj
  nt=$(stat -c %s $O.trim)
  same=yes
  cmp -s $O.trim $O.sj || same=NO
  # the trimmed output is the full output with a different second header word and a shorter tail
  tail -c +17 $O.full | head -c $((nt - 16)) > $O.a; tail -c +17 $O.trim > $O.b; cmp -s $O.a $O.b || same=NO
  echo "# size $(basename $f) input $(stat -c %s $f) full $(stat -c %s $O.full) trim $nt identical $same"
done
rm -f $O.*
./proc_bench $RS $RL in/*.json -- verified=./verified trim=./trim verified@file=./verified@$O.out trim@file=./trim@$O.out \
  simdjson_write@file=./simdjson_write@$O.out simdjson_dom=./simdjson_dom yyjson_insitu=./yyjson_insitu
