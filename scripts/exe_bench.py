#!/usr/bin/env python3
"""Benchmark exe/simdjson as a whole Linux process against programs built from other libraries.

    python3 -I scripts/exe_bench.py [REPS_SMALL] [REPS_LARGE]

Runs scripts/exe_bench.sh in a Linux container (Docker image a64-kbuild:trixie, which has clang;
no network is used: the libraries are the sources already in build/third_party). Prints, per
input file, each program's median wall-clock time and throughput, and the ratio of the best
competitor to exe/simdjson. The raw lines are kept in build/exe/bench_raw.txt.

Hard limit: the container is killed after 20 minutes.
"""
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
IMAGE = "a64-kbuild:trixie"


def main():
    reps = sys.argv[1:3]
    cmd = ["docker", "run", "--rm", "-v", "%s:%s:ro" % (ROOT, ROOT), IMAGE,
           "sh", ROOT + "/scripts/exe_bench.sh", ROOT] + reps
    out = subprocess.run(cmd, check=True, capture_output=True, text=True, timeout=1200).stdout
    os.makedirs(os.path.join(ROOT, "build", "exe"), exist_ok=True)
    open(os.path.join(ROOT, "build", "exe", "bench_raw.txt"), "w").write(out)
    rows = {}
    order = []
    for line in out.splitlines():
        if line.startswith("#"):
            print(line)
            continue
        f, size, prog, med, best, code, user, sys_, flt = line.split()
        if f not in rows:
            rows[f] = {}
            order.append(f)
        rows[f][prog] = (int(size), float(med), float(best), int(code), float(user), float(sys_), float(flt))
    progs = ["verified", "simdjson_dom", "yyjson", "yyjson_insitu", "sonic", "readonly", "verified_to_file"]
    print("\nmedian wall time per run, ms (GB/s of input)")
    print("%-26s %9s " % ("file", "MB") + " ".join("%18s" % p for p in progs) + "   verified vs best other")
    for f in order:
        r = rows[f]
        size = r["verified"][0]
        cells = []
        for p in progs:
            _, med, _, code = r[p][:4]
            cells.append("%8.2f (%5.2f)%s" % (med / 1e3, size / med / 1e3, " " if code == 0 else "!"))
        others = {p: r[p][1] for p in progs if p not in ("verified", "readonly", "verified_to_file")}
        bp = min(others, key=others.get)
        print("%-26s %9.2f " % (f, size / 1e6) + " ".join("%18s" % c for c in cells) +
              "   %.2fx (%s); writing a file %.2fx" %
              (others[bp] / r["verified"][1], bp, others[bp] / r["verified_to_file"][1]))
    print("\nwhere the time goes, mean per run: user ms / system ms / page faults")
    print("%-26s " % "file" + " ".join("%26s" % p for p in progs))
    for f in order:
        r = rows[f]
        print("%-26s " % f + " ".join("%26s" % ("%.2f / %.2f / %d" % (r[p][4] / 1e3, r[p][5] / 1e3, r[p][6])) for p in progs))


if __name__ == "__main__":
    main()
