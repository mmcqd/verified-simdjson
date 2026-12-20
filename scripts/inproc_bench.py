#!/usr/bin/env python3
"""In-process parse benchmark, the same harness on macOS and on Linux.

    python3 -I scripts/inproc_bench.py [--format-only]

Runs scripts/inproc_bench.sh natively (macOS) and in a Linux container (Docker image
verified-simdjson-bench:trixie, built via `make bench-image`; no network is used), and prints
the two side by side: the proved kernels
called directly against simdjson, yyjson and sonic-cpp, input in memory, buffers warm and reused,
only the parse call timed. Raw lines are kept in build/exe/inproc_{macos,linux}.txt;
`--format-only` prints the tables from those files without running anything.

Hard limit: each of the two runs is killed after 15 minutes.
"""
import math
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
IMAGE = os.environ.get("BENCH_IMAGE", "verified-simdjson-bench:trixie")
PARSERS = ["verified", "stage1", "v_exe", "v_aligned", "simdjson", "yyjson", "yy_insitu", "sonic"]
OTHERS = ["simdjson", "yyjson", "yy_insitu", "sonic"]


def raw_path(system):
    return os.path.join(ROOT, "build", "exe", "inproc_%s.txt" % system)


def run():
    os.makedirs(os.path.join(ROOT, "build", "exe"), exist_ok=True)
    sh = os.path.join(ROOT, "scripts", "inproc_bench.sh")
    cmds = {
        "macos": ["sh", sh, ROOT, os.path.join(ROOT, "build", "inproc")],
        "linux": ["docker", "run", "--rm", "-v", "%s:%s:ro" % (ROOT, ROOT), IMAGE, "sh", sh, ROOT, "/tmp/inproc"],
    }
    for system, cmd in cmds.items():
        print("running on %s ..." % system, file=sys.stderr)
        out = subprocess.run(cmd, check=True, capture_output=True, text=True, timeout=900).stdout
        open(raw_path(system), "w").write(out)


def load(system):
    """{mode: {file: (bytes, {parser: median_ns})}}, the header line, and the file order."""
    modes, header, order, mode = {}, "", [], None
    for line in open(raw_path(system)).read().splitlines():
        if line.startswith("# system"):
            header = line[2:]
        elif line.startswith("# mode"):
            mode = line.split()[2]
            modes[mode] = {}
        elif not line.startswith("#"):
            w = line.split()
            if w[0] not in order:
                order.append(w[0])
            modes[mode][w[0]] = (int(w[1]), {p: float(w[3 + 2 * i]) for i, p in enumerate(PARSERS)})
    return modes, header, order


def geomean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def table(title, rows, order):
    print("\n%s: GB/s, median (higher is better)" % title)
    print("%-24s %7s " % ("file", "MB") + " ".join("%9s" % p for p in PARSERS) + "   verified vs best other")
    ratios = []
    for f in order:
        size, t = rows[f]
        best = min(OTHERS, key=lambda p: t[p])
        ratios.append(t[best] / t["verified"])
        print("%-24s %7.2f " % (f, size / 1e6) + " ".join("%9.2f" % (size / t[p]) for p in PARSERS) +
              "   %.2fx (%s)" % (ratios[-1], best))
    print("%-24s %7s " % ("geometric mean", "") +
          " ".join("%9.2f" % geomean([rows[f][0] / rows[f][1][p] for f in order]) for p in PARSERS) +
          "   %.2fx (lowest %.2fx)" % (geomean(ratios), min(ratios)))


def main():
    if "--format-only" not in sys.argv:
        run()
    mac, mh, order = load("macos")
    lin, lh, _ = load("linux")
    print("macOS: " + mh)
    print("Linux: " + lh)
    table("macOS, in process", mac["default"], order)
    table("Linux, in process", lin["default"], order)
    if "hugepages" in lin:
        table("Linux, in process, buffers on 2 MiB pages", lin["hugepages"], order)
    print("\nLinux time / macOS time, same parser and file")
    print("%-24s " % "file" + " ".join("%9s" % p for p in PARSERS))
    for f in order:
        print("%-24s " % f + " ".join("%9.2f" % (lin["default"][f][1][p] / mac["default"][f][1][p]) for p in PARSERS))
    print("%-24s " % "geometric mean" + " ".join(
        "%9.2f" % geomean([lin["default"][f][1][p] / mac["default"][f][1][p] for f in order]) for p in PARSERS))


if __name__ == "__main__":
    main()
