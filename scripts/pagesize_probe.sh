#!/bin/sh
# Build and run the three page-size probes. Runs INSIDE a Linux container that has clang:
#
#   R=$(pwd); docker run --rm -v "$R:$R:ro" verified-simdjson-bench:trixie sh $R/scripts/pagesize_probe.sh $R
#
# What they show (Apple M4 under virtualization, Linux 4 KB pages + transparent huge pages):
# Stage 2 loses 20-40% on string-heavy files exactly when its two output buffers, the tape and
# the string buffer, are on different page sizes; no other buffer's page size matters, and nor
# does any buffer's offset within a page. A plain C loop with two interleaved store streams
# shows the same (bench/exe/store_mix.c), so it is the processor, not the kernels. The
# executable's heap is all 4 KB pages unless the system has huge pages always on; then, for
# files of roughly 50 KB to a few MB, about half of the possible heap positions put the two
# buffers on different page sizes (bench/exe/exe_thp_emul.cpp emulates that).
set -e
R=$1
mkdir -p /tmp/pagesize_probe; cd /tmp/pagesize_probe
clang -march=armv8.4-a+aes+sha3 -c $R/asm/stage1.S -o stage1.o
clang -march=armv8.4-a+aes+sha3 -c $R/asm/stage2.S -o stage2.o
FL="-mcpu=${2:-apple-m4} -O3 -static"
clang++ $FL -std=c++17 $R/bench/exe/pagesize_mix.cpp stage1.o stage2.o -o pagesize_mix
clang++ $FL -std=c++17 $R/bench/exe/exe_thp_emul.cpp stage1.o stage2.o -o exe_thp_emul
clang $FL $R/bench/exe/store_mix.c -o store_mix
T=$R/build/tapespec/tables.bin
echo "== every assignment of page size to the buffers (buf tape bitmap idx strbuf): both stages / Stage 1, GB/s"
for f in update-center twitter canada; do echo "-- $f"; ./pagesize_mix $T $R/build/jsonexamples/$f.json; done
echo "== two interleaved streams in plain C"
./store_mix
echo "== the executable's layout in a heap on huge pages, per start offset: GB/s:tape first,last page/strings first,last page"
./exe_thp_emul $T $R/build/jsonexamples/*.json
