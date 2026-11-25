"""Parameterized generator for all 4 dense flatten proofs:
  - nobs_flatten_dense_spec
  - bs_flatten_dense_spec
  - utf8_flatten_dense_spec
  - drain_dense_spec (includes leading fmov/cnt.8b/fmov and no trailing branch)
"""
from common import N, fld, pc, fetch, have_fetch, pres_block

# Layout of the dense core, relative to `dense_base`:
#   +0x00        add x17, x28, #0x4000  (1 symbolic)
#   +0x04        mov.16b v16, v14       (step_mov16b)
#   +0x08        movi.4s v17, #8        (step_movi4s_8)
#   +0x0c + 0x24 * k   one 9-instruction group per mask byte k = 0..7:
#       +0x00, +0x04   symbolic (extract byte k of mask, compute LUT address)
#       +0x08          ldp q0, q1, [x4] (step_lut_ldp)
#       +0x0c, +0x10   add.4s           (step_add4s)
#       +0x14          stp q0, q1, [x2] (step_out_stp)
#       +0x18, +0x1c   symbolic (extract byte k of popcnt, advance x2)
#       +0x20          add.4s v16, v16, v17 (for k < 7); for k = 7: `b done` if has_branch
GROUP = 0x24


def last_addr(entry_addr, has_cnt=False, has_branch=True):
    dense_base = entry_addr + (0x0c if has_cnt else 0)
    group0 = dense_base + 0x0c
    return group0 + GROUP * 7 + (0x20 if has_branch else 0x1c)


def header(name, entry_pc, exit_pc, pres, has_cnt=False):
    if has_cnt:
        doc = (
            f"/-- Drain-loop dense flatten (`{entry_pc}` to `{exit_pc}`):\n"
            f"    `cnt.8b` per-byte popcount followed by the interleaved 8 KB dense LUT. -/\n"
        )
        hx11 = ""
    else:
        doc = (
            f"/-- Dense path (`{entry_pc}` to `{exit_pc}`):\n"
            f"    the interleaved 8 KB LUT, correct for every `mask`. -/\n"
        )
        hx11 = "    (hx11 : s.readReg64 (.gpr 11#5) = popcntWord mask)\n"
    return (
        doc
        + f"theorem {name} (base lutBase outBase mask : BitVec 64)\n"
        + f"    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)\n"
        + f"    (hrun : s.status = .Running) (hpc : s.pc = {entry_pc})\n"
        + f"    (hx10 : s.readReg64 (.gpr 10#5) = mask)\n"
        + hx11
        + f"    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))\n"
        + f"    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)\n"
        + f"    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)\n"
        + f"    (hx28 : s.readReg64 (.gpr 28#5) = lutBase) :\n"
        + f"    SepWP (stage1WordsProgram base) ({exit_pc}) s\n"
        + f"      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)\n"
        + f"      (FlattenPost {pres} s lutBase outBase mask baseIdx written cap arr) := by\n"
    )


def dense_script(entry_addr, pres, has_cnt=False, has_branch=True, stop=None, trace=False):
    dense_base = entry_addr + (0x0c if has_cnt else 0)
    group0 = dense_base + 0x0c
    last = group0 + GROUP * 7 + 0x20

    L = []
    A = L.append
    A("  have hlen := bitsOfU64_length mask")
    A("  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask")
    A("  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := popcnt_fields mask")
    A("  have e0 : outBase + BitVec.ofNat 64 (4 * written) =\n      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl")
    for k in range(8):
        A(f"  have e{k+1} : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask {k})) +\n      BitVec.ofNat 64 (cntAt mask {k}) <<< 2 =\n      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask {k+1})) :=\n    x2_step outBase written (preCnt mask {k}) (cntAt mask {k}) _ rfl")

    ints = [dense_base]
    for k in range(8):
        B = group0 + GROUP * k
        ints += [B, B + 4, B + 0x18, B + 0x1c]
    if has_branch:
        ints.append(last)
    for o in ints:
        A(have_fetch(o))

    if has_cnt:
        A(f"  refine step_fmov_d_x (pc' := {pc(entry_addr+4)}) (r := .gpr 10#5) {N} {N} ({fetch(entry_addr)}) rfl {N} (by pc4) ?_")
        A(f"  refine step_cnt8b (pc' := {pc(entry_addr+8)}) {N} {N} ({fetch(entry_addr+4)}) {N} (by pc4) ?_")
        A(f"  refine step_fmov_x_d (pc' := {pc(entry_addr+0xc)}) (r := .gpr 11#5) {N} {N} ({fetch(entry_addr+8)}) rfl {N} (by pc4) ?_")
        A("  simp only [trunc64_zext128]")

    A("  wp_sym_steps 1")
    A(f"  refine step_mov16b (pc' := {pc(dense_base+8)}) {N} {N} ({fetch(dense_base+4)}) {N} (by pc4) ?_")
    A(f"  refine step_movi4s_8 (pc' := {pc(dense_base+0xc)}) {N} {N} ({fetch(dense_base+8)}) (by pc4) ?_")
    for k in range(8):
        if stop is not None and k == stop:
            A("  trace_state")
            A("  sorry")
            return "\n".join(L)
        B = group0 + GROUP * k
        A(f"  -- byte {k}")
        A("  wp_sym_steps 2")
        A(f"  refine step_lut_ldp (pc' := {pc(B+0xc)}) (m := {fld('mask',k)}) {N} {N} ({fetch(B+8)})\n    {N} hm{k} (byteAt mask {k}).isLt (by pc4) ?_")
        A(f"  refine step_add4s (pc' := {pc(B+0x10)}) {N} {N} ({fetch(B+0xc)}) {N} {N} (by pc4) ?_")
        A(f"  refine step_add4s (pc' := {pc(B+0x14)}) {N} {N} ({fetch(B+0x10)}) {N} {N} (by pc4) ?_")
        A(f"  refine step_out_stp (pc' := {pc(B+0x18)}) (written + preCnt mask {k}) {N} {N} ({fetch(B+0x14)})\n    {N} {N} {N}\n    (by have := preCnt_mono mask (show {k} ≤ 8 by omega); omega) (by pc4) ?_")
        A(f"  intro mem{k}")
        if k < 7:
            A("  wp_sym_steps 2")
            A(f"  refine step_add4s (pc' := {pc(B+0x24)}) {N} {N} ({fetch(B+0x20)}) {N} {N} (by pc4) ?_")
        else:
            A(f"  wp_sym_steps {3 if has_branch else 2}")

    A(f"  refine SepWP.done {N} {N} ?_")
    if trace:
        A("  trace_state")
        A("  sorry")
        return "\n".join(L)
    A("  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩")
    A("  · simp only [add4s_splat32, BitVec.add_assoc]")
    for k in range(7, -1, -1):
        hoff = "(BitVec.add_zero _).symm" if k == 0 else "rfl"
        A(f"    refine FlatInv.dense_step ?_ {hoff}")
    A("    exact FlatInv.init arr written")
    A("  · rw [hlen]; wp_norm_lhs")
    A(f"  · unfold {pres}")
    pres_block(L, pres, {28: "hx28"}, {14: "hv14"})
    return "\n".join(L)


def theorem(site, **kw):
    has_cnt = site.get("has_cnt", False)
    has_branch = site.get("has_branch", True)
    return (
        header(site["dense_name"], site["dense_pc"], site["exit_pc"], site["pres"], has_cnt=has_cnt)
        + dense_script(site["dense_addr"], site["pres"], has_cnt=has_cnt, has_branch=has_branch, **kw)
        + "\n"
    )
