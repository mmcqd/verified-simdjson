#!/usr/bin/env python3
"""Diagnostic inputs for the Stage 2 lab: number shapes the standard benchmark files do not contain.

usage: scripts/exp2/gen_diag.py [OUTDIR=build/diag]     then: scripts/s2lab.sh fair 30 build/diag

fixed vs varied files hold the same kind of number, but in `varied` the digit counts are random, so
every shape-dependent branch in a number parser is unpredictable. The gap between the two is the
cost of branch misprediction, not of arithmetic.
"""
import os, random, sys

out = sys.argv[1] if len(sys.argv) > 1 else "build/diag"
os.makedirs(out, exist_ok=True)
random.seed(1)
d = lambda k: "".join(random.choice("0123456789") for _ in range(k))
nz = lambda: random.choice("123456789")
sign = lambda: random.choice(["", "-"])


def emit(name, gen, n=120000):
    with open(os.path.join(out, name + ".json"), "w") as f:
        f.write("[" + ",".join(gen() for _ in range(n)) + "]")


emit("flt_fixed_2_15", lambda: "-" + nz() + d(1) + "." + d(14) + nz())
emit("flt_fixed_1_6", lambda: nz() + "." + d(5) + nz())
emit("flt_varied", lambda: sign() + nz() + d(random.randint(0, 2)) + "." + d(random.randint(0, 14)) + nz())
emit("flt_frac17", lambda: sign() + "0." + d(16) + nz())           # a double printed with 17 digits
emit("flt_exp", lambda: nz() + "." + d(random.randint(1, 14)) + nz() + "e" + random.choice(["-", "+", ""])
     + str(random.randint(0, 30)))
emit("int_fixed8", lambda: nz() + d(7))
emit("int_varied", lambda: sign() + nz() + d(random.randint(0, 17)))
