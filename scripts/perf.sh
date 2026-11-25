#!/bin/zsh
# usage: scripts/perf.sh k_base k_variant ...   (kernels live in asm/exp/<name>.S)
set -e
cd "$(dirname "$0")/.."
mkdir -p build/exp
echo 'K(simdjson_stage1_lut)' > bench/exp/kernels.inc
objs=(build/stage1.o)
for k in "$@"; do
  echo "K($k)" >> bench/exp/kernels.inc
  clang -arch arm64 -mcpu=native -c asm/exp/$k.S -o build/exp/$k.o
  objs+=(build/exp/$k.o)
done
clang -arch arm64 -mcpu=native -O3 -Iinclude -c asm/stage1_lut.c -o build/exp/lut.o
clang++ -arch arm64 -mcpu=native -O3 -std=c++20 -Iinclude -Ibench/exp bench/exp/perf.cpp $objs build/exp/lut.o -o build/exp/perf
./build/exp/perf
