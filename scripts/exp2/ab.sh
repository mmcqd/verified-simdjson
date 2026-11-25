#!/bin/zsh
# A/B lab for the stage1x + k3 pipeline: interleaved timing of several variants in one process.
#   scripts/exp2/ab.sh [-f "file1 file2 ..."] NAME[:S1XDIR[:K3DIR]] ...
# A variant NAME lives in build/exp2/var/NAME/{s1x.S,k3.S}; `S1XDIR`/`K3DIR` take that one file
# from another variant. `scripts/exp2/ab.sh save NAME` snapshots the working tree as a variant.
set -e
cd "$(dirname "$0")/../.."
V=build/exp2/var
if [[ $1 == save ]]; then
  mkdir -p $V/$2
  python3 scripts/exp2/gen_s1x.py >/dev/null
  cp asm/exp/s1x.S $V/$2/s1x.S
  cp asm/exp2/k3.S $V/$2/k3.S
  cp scripts/exp2/gen_s1x.py $V/$2/gen_s1x.py
  echo "saved variant $2"
  exit 0
fi
files=""
if [[ $1 == -f ]]; then files=$2; shift 2; fi
mkdir -p build/exp2/ab
: > build/exp2/ab/variants.inc
objs=()
for spec in "$@"; do
  parts=(${(s/:/)spec})
  n=$parts[1]; a=${parts[2]:-$n}; b=${parts[3]:-$n}
  sed "s/_simdjson_stage1x/_ab_s1x_$n/g" $V/$a/s1x.S > build/exp2/ab/s1x_$n.S
  sed "s/_simdjson_stage2_k3/_ab_k3_$n/g" $V/$b/k3.S > build/exp2/ab/k3_$n.S
  clang -arch arm64 -mcpu=native -c build/exp2/ab/s1x_$n.S -o build/exp2/ab/s1x_$n.o
  clang -arch arm64 -mcpu=native -c build/exp2/ab/k3_$n.S -o build/exp2/ab/k3_$n.o
  objs+=(build/exp2/ab/s1x_$n.o build/exp2/ab/k3_$n.o)
  echo "V($n)" >> build/exp2/ab/variants.inc
done
clang++ -arch arm64 -mcpu=native -O3 -std=c++20 -Iinclude -Ibench/exp2 -Ibuild/exp2/ab bench/exp2/ab_main.cpp \
  $objs build/exp2/lut.o build/stage1.o -o build/exp2/ab/ab
./build/exp2/ab/ab ${=files}
