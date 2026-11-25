#!/bin/zsh
# Differential fuzz of two stage1x variants: scripts/exp2/s1diff.sh REF_S1X.S CAND_S1X.S [iters]
set -e
cd "$(dirname "$0")/../.."
mkdir -p build/exp2/ab
sed "s/_simdjson_stage1x/_s1x_A/g" $1 > build/exp2/ab/diffA.S
sed "s/_simdjson_stage1x/_s1x_B/g" $2 > build/exp2/ab/diffB.S
clang -arch arm64 -mcpu=native -c build/exp2/ab/diffA.S -o build/exp2/ab/diffA.o
clang -arch arm64 -mcpu=native -c build/exp2/ab/diffB.S -o build/exp2/ab/diffB.o
clang++ -arch arm64 -mcpu=native -O2 -std=c++20 -Iinclude bench/exp2/s1x_diff.cpp build/exp2/ab/diffA.o \
  build/exp2/ab/diffB.o build/exp2/lut.o build/stage1.o -o build/exp2/ab/s1x_diff
./build/exp2/ab/s1x_diff ${3:-300000}
