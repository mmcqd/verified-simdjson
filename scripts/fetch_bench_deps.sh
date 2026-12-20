#!/usr/bin/env bash
# Fetch the pinned competitor libraries and JSON benchmark corpora into build/
# so `make inproc-bench` and `make exe-bench` work on a fresh clone.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

mkdir -p build/third_party build/jsonexamples build/heldout build/tapespec

clone_pinned() {
  local dir="$1" url="$2" commit="$3"
  if [ -d "$dir/.git" ]; then
    echo "already present: $dir"
    return
  fi
  mkdir -p "$dir"
  git -C "$dir" init -q
  git -C "$dir" remote add origin "$url"
  git -C "$dir" fetch --depth 1 origin "$commit"
  git -C "$dir" checkout -q FETCH_HEAD
}

# Pinned commits matching the README benchmark tables (full 40-char SHAs required by git fetch --depth 1)
clone_pinned build/third_party/simdjson  https://github.com/simdjson/simdjson.git  b26f71a0f9144360e586d05810f007924f0ffb6b
clone_pinned build/third_party/yyjson    https://github.com/ibireme/yyjson.git     be9bd74bb3c96e00006c2075c330a6b8b90123dc
clone_pinned build/third_party/sonic-cpp https://github.com/bytedance/sonic-cpp.git 3ecbef21a42ebc67ef1bbf7ba72d76c44472eee1

# Standard 10 simdjson jsonexamples files
for f in canada.json citm_catalog.json github_events.json gsoc-2018.json marine_ik.json \
         mesh.json numbers.json random.json twitter.json update-center.json; do
  if [ ! -f "build/jsonexamples/$f" ]; then
    cp "build/third_party/simdjson/jsonexamples/$f" "build/jsonexamples/$f"
  fi
done

# 65 MB / 67 MB array benchmarks (29x canada.json, 106x twitter.json)
python3 - << 'EOF'
from pathlib import Path

def make_big(src: str, dst: str, reps: int) -> None:
    p = Path(dst)
    if p.exists():
        return
    body = Path(src).read_bytes().strip()
    p.write_bytes(b"[" + b",".join([body] * reps) + b"]\n")
    print(f"wrote {dst} ({p.stat().st_size} bytes)")

make_big("build/jsonexamples/canada.json",  "build/heldout/zz_big_canada64M.json",  29)
make_big("build/jsonexamples/twitter.json", "build/heldout/zz_big_twitter64M.json", 106)
EOF

# Generate the 13,392-byte Stage 2 table block for inproc_bench / gen_exe
if [ ! -f build/tapespec/tables.bin ]; then
  clang++ -std=c++20 -O2 -Ibench/exp2 scripts/spec/tables_dump.cpp -o build/tapespec/tables_dump
  ./build/tapespec/tables_dump build/tapespec/tables.bin
fi

echo "Done. Build the Linux benchmark container with: make bench-image"
