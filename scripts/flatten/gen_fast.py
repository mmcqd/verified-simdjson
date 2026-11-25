"""Parameterized generator for all 3 fast flatten proofs:
  - nobs_flatten_fast_spec
  - bs_flatten_fast_spec
  - utf8_flatten_fast_spec (precomputed prefix sums in x17/x15, trailing branch to utf8_nobs_done)
"""
from common import N, fld, pc, fetch, have_fetch, pres_block


def layout(entry_addr, precomputed_prefix=False):
    if precomputed_prefix:
        # utf8_flatten_fast:
        #   +0x00 .. +0x1c   8 symbolic (byte extraction of x10; x17 already holds prefix sums)
        #   +0x20 .. +0x3c   8 x ldr q
        #   +0x40 .. +0x5c   8 x add.4s
        #   +0x60 .. +0x94   14 symbolic (7 byte extracts of x17, 7 add cursor updates)
        #   +0x98 .. +0xb4   8 x str q
        #   +0xb8 .. +0xbc   2 symbolic (add x2, x2, x15, lsl #2; b utf8_nobs_done)
        return (
            (entry_addr, 8),
            entry_addr + 0x20,
            entry_addr + 0x40,
            (entry_addr + 0x60, 14),
            entry_addr + 0x98,
            (entry_addr + 0xb8, 2),
        )
    # nobs / bs fast:
    #   +0x00 .. +0x20   9 symbolic (mul x17, x11, x29 + 8 byte extracts of x10)
    #   +0x24 .. +0x40   8 x ldr q
    #   +0x44 .. +0x60   8 x add.4s
    #   +0x64 .. +0x9c   15 symbolic (8 byte extracts of x17, 7 add cursor updates)
    #   +0xa0 .. +0xbc   8 x str q
    #   +0xc0            1 symbolic (add x2, x2, x12, lsl #2); falls through to done
    return (
        (entry_addr, 9),
        entry_addr + 0x24,
        entry_addr + 0x44,
        (entry_addr + 0x64, 15),
        entry_addr + 0xa0,
        (entry_addr + 0xc0, 1),
    )


def header(name, entry_pc, exit_pc, pres, precomputed_prefix=False):
    if precomputed_prefix:
        extra_hyps = (
            "    (hx17 : s.readReg64 (.gpr 17#5) = popcntWord mask * 0x0101010101010101#64)\n"
            "    (hx15 : s.readReg64 (.gpr 15#5) = (popcntWord mask * 0x0101010101010101#64) >>> 56)\n"
        )
        hx29 = ""
    else:
        extra_hyps = "    (hx11 : s.readReg64 (.gpr 11#5) = popcntWord mask)\n"
        hx29 = "    (hx29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64)\n"
    return (
        f"/-- Fast path (`{entry_pc}` to `{exit_pc}`):\n"
        f"    SWAR `MUL` prefix sums and the 4-copy LUT, correct when every byte of `mask` has at most\n"
        f"    4 set bits. -/\n"
        f"theorem {name} (base lutBase outBase mask : BitVec 64)\n"
        f"    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)\n"
        f"    (hrun : s.status = .Running) (hpc : s.pc = {entry_pc})\n"
        f"    (hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4)\n"
        f"    (hx10 : s.readReg64 (.gpr 10#5) = mask)\n"
        + extra_hyps
        + f"    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))\n"
        + f"    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)\n"
        + f"    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)\n"
        + f"    (hv15 : s.readVReg128 15#5 = splat32 (baseIdx + 32#32))\n"
        + f"    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)\n"
        + f"    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)\n"
        + f"    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)\n"
        + f"    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)\n"
        + hx29
        + f"    :\n"
        + f"    SepWP (stage1WordsProgram base) ({exit_pc}) s\n"
        + f"      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)\n"
        + f"      (FlattenPost {pres} s lutBase outBase mask baseIdx written cap arr) := by\n"
    )


def idxtxt(c, k):
    b = f"(byteAt mask {k}).toNat * 4"
    return b if c == 0 else f"{1024*c} + {b}"


def fast_script(entry_addr, pres, precomputed_prefix=False, trace_at=None):
    sym_a, ldr, add, sym_b, st, sym_c = layout(entry_addr, precomputed_prefix)
    L = []
    A = L.append
    A("  have hle' : ∀ k, k < 8 → cntAt mask k ≤ 4 := fun k hk => hle ⟨k, hk⟩")
    A("  have hlen := bitsOfU64_length mask")
    A("  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask")
    A("  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8⟩ := prefix_fields mask hle'")
    A("  have b0 : lutBase + BitVec.ofNat 64 (4096 * 0) = lutBase := BitVec.add_zero _")
    for c in (1, 2, 3):
        A(f"  have b{c} : lutBase + BitVec.ofNat 64 (4096 * {c}) = lutBase + {4096*c}#64 := rfl")
    A("  have e0 : outBase + BitVec.ofNat 64 (4 * written) =\n      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl")
    for k in range(1, 9):
        A(f"  have e{k} := x2_step0 outBase written (preCnt mask {k})")
    for start, n in (sym_a, sym_b, sym_c):
        for o in range(start, start + 4 * n, 4):
            A(have_fetch(o))
    A(f"  wp_sym_steps {sym_a[1]}")
    if trace_at == "a":
        A("  trace_state")
        A("  sorry")
        return "\n".join(L)
    for k in range(8):
        c = k % 4
        o = ldr + 4 * k
        A(f"  refine step_lut_ldr (pc' := {pc(o+4)}) (m := {fld('mask',k)}) (idx := {idxtxt(c,k)}) {c}\n    {N} {N} ({fetch(o)}) (by rw [b{c}]; wp_norm_lhs) {N} (by omega) hm{k} (byteAt mask {k}).isLt (by omega) (by pc4) ?_")
    for k in range(8):
        o = add + 4 * k
        A(f"  refine step_add4s (pc' := {pc(o+4)}) {N} {N} ({fetch(o)}) {N} {N} (by pc4) ?_")
    A(f"  wp_sym_steps {sym_b[1]}")
    if trace_at == "b":
        A("  trace_state")
        A("  sorry")
        return "\n".join(L)
    for k in range(8):
        o = st + 4 * k
        A(f"  refine step_out_str (pc' := {pc(o+4)}) (written + preCnt mask {k}) {N} {N} ({fetch(o)})\n    {N} {N} (by have := preCnt_mono mask (show {k} ≤ 8 by omega); omega) (by pc4) ?_")
        A(f"  intro mem{k}")
    A(f"  wp_sym_steps {sym_c[1]}")
    A(f"  refine SepWP.done {N} {N} ?_")
    A("  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩")
    for k in range(7, -1, -1):
        c = k % 4
        hoff = f"(bv32_fast_hi baseIdx {c})" if k >= 4 else f"(bv32_fast_lo baseIdx {c})"
        prefix = "  · " if k == 7 else "    "
        A(f"{prefix}refine FlatInv.fast_step (c := {c}) ?_ (hle' {k} (by omega)) (by omega) (by omega) {hoff}")
    A("    exact FlatInv.init arr written")
    A("  · rw [hlen]; wp_norm_lhs")
    A(f"  · unfold {pres}")
    gh = {28: "hx28", 27: "hx27", 30: "hx30", 20: "hx20"}
    if not precomputed_prefix:
        gh[29] = "hx29"
    pres_block(L, pres, gh, {14: "hv14", 15: "hv15"})
    return "\n".join(L)


def theorem(site, **kw):
    return (
        header(
            site["fast_name"],
            site["fast_pc"],
            site["exit_pc"],
            site["pres"],
            precomputed_prefix=site["precomputed_prefix"],
        )
        + fast_script(
            site["fast_addr"],
            site["pres"],
            precomputed_prefix=site["precomputed_prefix"],
            **kw,
        )
        + "\n"
    )
