#!/bin/zsh
# Stage 2 speed lab. usage: scripts/s2lab.sh [bench [iters] | check LISTFILE CAND]
# Candidates are bench/exp2/cand_*.cpp (and asm/exp2/*.S); each defines `s2_<name>`.
set -e
cd "$(dirname "$0")/.."
mkdir -p build/exp2
SP=$(brew --prefix simdjson)
: > bench/exp2/cands.inc
objs=()
for f in bench/exp2/cand_*.cpp(N); do
  n=${${f:t:r}#cand_}
  echo "C(s2_$n)" >> bench/exp2/cands.inc
  o=build/exp2/$n.o
  clang++ -arch arm64 -mcpu=native -O3 -std=c++20 -Iinclude -Ibench/exp2 -c $f -o $o
  objs+=($o)
done
python3 scripts/exp2/gen_s1x.py >/dev/null
python3 scripts/exp2/gen_k2.py >/dev/null
# assembly kernels: asm/exp2/<name>.S defines _simdjson_stage2_<name>; bench/exp2/cand_<name>.cpp wraps it
for f in asm/exp2/*.S(N); do
  o=build/exp2/asm_${f:t:r}.o
  clang -arch arm64 -mcpu=native -c $f -o $o
  [[ $(otool -r $o | wc -l) -le 1 ]] || { echo "$f has relocations"; exit 1; }
  objs+=($o)
done
[[ -f build/stage1.o ]] || clang -arch arm64 -mcpu=native -c asm/stage1.S -o build/stage1.o
clang -arch arm64 -mcpu=native -O3 -Iinclude -c asm/stage1_lut.c -o build/exp2/lut.o
clang -arch arm64 -mcpu=native -c asm/exp/s1x.S -o build/exp2/s1x.o
clang++ -arch arm64 -mcpu=native -O3 -std=c++20 -Iinclude -Ibench/exp2 -I$SP/include bench/exp2/s2_main.cpp \
  $objs build/stage1.o build/exp2/s1x.o build/exp2/lut.o $SP/lib/libsimdjson_static.a -o build/exp2/s2lab
[[ $# -eq 0 ]] && exit 0
./build/exp2/s2lab "$@"
