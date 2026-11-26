#!/bin/sh
# Build and run bench/exe/inproc_bench.cpp (the in-process parse benchmark) on this system:
# macOS natively, or Linux inside a container that has clang (see scripts/inproc_bench.py).
#
#   inproc_bench.sh ROOT WORKDIR [CPU]
#
# CPU is the -mcpu for the Linux build (default apple-m4, the machine this is run on). It has to
# be named: inside the Linux VM the processor's identity is hidden, `-mcpu=native` resolves to
# `generic`, and the libraries would be compiled without tuning for the processor (and the
# kernels, which use PMULL and EOR3, would not assemble).
#
# The libraries are the sources in build/third_party; the kernels are asm/stage1.S and
# asm/stage2.S, assembled here. Same sources and the same -O3 -mcpu=native on both systems.
set -e
ROOT=$1; W=$2; CPU=${3:-apple-m4}
TP=$ROOT/build/third_party
mkdir -p "$W"; cd "$W"
if [ "$(uname -s)" = Darwin ]; then FL="-arch arm64 -mcpu=native -O3 -DNDEBUG"; LD=""
else FL="-mcpu=$CPU -O3 -DNDEBUG"; LD="-static"; fi
INC="-I$TP/simdjson/singleheader -I$TP/yyjson/src -I$TP/sonic-cpp/include"
clang++ $FL -std=c++17 $INC -c $TP/simdjson/singleheader/simdjson.cpp -o simdjson.o
clang $FL $INC -c $TP/yyjson/src/yyjson.c -o yyjson.o
AS="$FL"; [ "$(uname -s)" = Darwin ] || AS="-march=armv8.4-a+aes+sha3"
clang $AS -c $ROOT/asm/stage1.S -o stage1.o
clang $AS -c $ROOT/asm/stage2.S -o stage2.o
clang++ $FL -std=c++17 $INC $LD $ROOT/bench/exe/inproc_bench.cpp simdjson.o yyjson.o stage1.o stage2.o -o inproc_bench
FILES="$ROOT/build/jsonexamples/*.json"
for f in "$ROOT"/build/heldout/zz_big_*.json; do [ -f "$f" ] && FILES="$FILES $f"; done
echo "# system $(uname -s) $(uname -m) $(uname -r), page $(getconf PAGESIZE), $(clang --version | head -1), flags $FL"
echo "# mode default"
./inproc_bench $ROOT/build/tapespec/tables.bin $FILES
if [ "$(uname -s)" = Linux ]; then
  # the same again with every malloc'ed buffer on transparent huge pages (2 MiB)
  echo "# mode hugepages (thp: $(cat /sys/kernel/mm/transparent_hugepage/enabled))"
  INPROC_HUGE=1 GLIBC_TUNABLES=glibc.malloc.hugetlb=1 ./inproc_bench $ROOT/build/tapespec/tables.bin $FILES
fi
