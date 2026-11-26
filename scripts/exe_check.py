#!/usr/bin/env python3
"""Test the Linux executable exe/simdjson against the verified pipeline's reference output.

    python3 -I scripts/exe_check.py TAPELIST [TAPELIST ...]
    python3 -I scripts/exe_check.py --run-only LIST [LIST ...]     (run only; one input path per line)

Each TAPELIST (written by scripts/spec/check_json_spec.py `tape stage2 ...`) has lines
`INPUT TAPE STRBUF` (the pipeline accepted INPUT; TAPE holds its tape words and STRBUF its
string buffer) or `INPUT - -` (rejected). The executable is run on every INPUT inside a Linux
container (Docker, image debian:bookworm, which must already be present), and must

  * exit 1 with empty stdout exactly when the pipeline rejected, and otherwise exit 0 with
  * stdout = [u64 nwords][u64 nstr][tape][string buffer], where nwords and the tape equal the
    reference, nstr is where the last string the tape refers to ends in the reference string
    buffer (0 if the tape has no string), and the string buffer written is the reference's
    first nstr bytes.

Hard limits: the container run is killed after 20 minutes; progress is the count of result files.
"""
import os
import struct
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXE = os.path.join(ROOT, "exe", "simdjson")
OUT = os.path.join(ROOT, "build", "exe", "out")


def strings_of(tape, strbuf):
    """(offset, bytes) of every string entry of the tape."""
    out = []
    i = 0
    while i < len(tape):
        w = tape[i]
        tag = w >> 56
        if tag == ord('"'):
            off = w & ((1 << 56) - 1)
            (n,) = struct.unpack_from("<I", strbuf, off)
            out.append((off, strbuf[off:off + 4 + n + 1]))
        i += 2 if tag in (ord("l"), ord("u"), ord("d")) else 1
    return out


def main():
    entries = []
    run_only = len(sys.argv) > 1 and sys.argv[1] == "--run-only"
    if run_only:
        # every line of the list is an input path; run the program and leave the results in OUT
        for lf in sys.argv[2:]:
            entries += [[line.strip(), "-", "-"] for line in open(lf) if line.strip()]
    for lf in ([] if run_only else sys.argv[1:]):
        for line in open(lf):
            parts = line.split()
            if len(parts) == 3:
                entries.append(parts)
    os.makedirs(OUT, exist_ok=True)
    for f in os.listdir(OUT):
        os.unlink(os.path.join(OUT, f))
    listfile = os.path.join(OUT, "list.txt")
    with open(listfile, "w") as f:
        f.write("".join(e[0] + "\n" for e in entries))
    entries = [[os.path.join(ROOT, x) if x != "-" else x for x in e] for e in entries]
    with open(listfile, "w") as f:
        f.write("".join(e[0] + "\n" for e in entries))
    mounts = {ROOT} | {os.path.dirname(e[0]) for e in entries if not e[0].startswith(ROOT + "/")}
    cmd = ["docker", "run", "--rm"]
    for m in sorted(mounts):
        cmd += ["-v", "%s:%s" % (m, m)]
    script = ('mkdir -p %s; ' % OUT +
              'k=0; while IFS= read -r f; do %s < "$f" > %s/$k.bin; echo $? > %s/$k.rc; k=$((k+1)); done < %s'
              % (EXE, OUT, OUT, listfile))
    cmd += ["debian:bookworm", "sh", "-c", script]
    subprocess.run(cmd, check=True, timeout=1200)
    if run_only:
        print("exe_check: ran %d inputs; results in %s" % (len(entries), OUT))
        return
    bad = 0
    accepted = 0
    for k, (path, tape_path, strbuf_path) in enumerate(entries):
        rc = int(open(os.path.join(OUT, "%d.rc" % k)).read())
        got = open(os.path.join(OUT, "%d.bin" % k), "rb").read()
        problem = None
        if tape_path == "-":
            if rc != 1 or got:
                problem = "pipeline rejects; exe exit %d, %d bytes" % (rc, len(got))
        else:
            accepted += 1
            ref_tape = open(tape_path, "rb").read()
            ref_str = open(strbuf_path, "rb").read()
            n = len(ref_tape) // 8
            if rc != 0:
                problem = "pipeline accepts; exe exit %d" % rc
            else:
                # the tape's first and last words are the roots; the entries are between them
                ref_words = struct.unpack("<%dQ" % n, ref_tape)
                used = max((off + len(b) for off, b in strings_of(ref_words[1:n - 1], ref_str)), default=0)
                if len(got) != 16 + 8 * n + used:
                    problem = "length %d, expected %d" % (len(got), 16 + 8 * n + used)
                else:
                    nwords, nstr = struct.unpack_from("<QQ", got, 0)
                    if (nwords, nstr) != (n, used):
                        problem = "header (%d, %d), expected (%d, %d)" % (nwords, nstr, n, used)
                    elif got[16:16 + 8 * n] != ref_tape:
                        problem = "tape differs"
                    elif got[16 + 8 * n:] != ref_str[:used]:
                        problem = "string buffer differs"
        if problem:
            bad += 1
            if bad <= 10:
                print("MISMATCH %s: %s" % (path, problem))
    print("exe_check: %d inputs (%d accepted), %d mismatches" % (len(entries), accepted, bad))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
