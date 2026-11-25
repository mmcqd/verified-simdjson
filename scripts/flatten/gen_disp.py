"""Parameterized generator for all 3 top-level dispatch flatten proofs:
  - nobs_flatten_spec   (9-op SWAR popcount + <= 4 test -> fast / dense)
  - bs_flatten_spec     (9-op SWAR popcount + <= 4 test -> fast / dense)
  - utf8_flatten_gt8_spec (dup.4s v14/v15 from w26 + <= 4 test -> fast / dense)
"""
from common import N, pc, fetch, have_fetch, pres_block


def header(site):
    name = site["disp_name"]
    entry_pc = site["disp_pc"]
    exit_pc = site["exit_pc"]
    pres = site["pres"]
    if site["mode"] == "swar9":
        return (
            f"/-- Full Stage 1B flatten (`{entry_pc}` to `{exit_pc}`):\n"
            f"    9-op SWAR per-byte popcount, SWAR `≤ 4` dispatch, then the fast or dense flatten path. -/\n"
            f"theorem {name} (base lutBase outBase mask : BitVec 64)\n"
            f"    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)\n"
            f"    (hrun : s.status = .Running) (hpc : s.pc = {entry_pc})\n"
            f"    (hx10 : s.readReg64 (.gpr 10#5) = mask)\n"
            f"    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))\n"
            f"    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)\n"
            f"    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)\n"
            f"    (hv15 : s.readVReg128 15#5 = splat32 (baseIdx + 32#32))\n"
            f"    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)\n"
            f"    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)\n"
            f"    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)\n"
            f"    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)\n"
            f"    (hx29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64)\n"
            f"    (hx25 : s.readReg64 (.gpr 25#5) = 0x0303030303030303#64) :\n"
            f"    SepWP (stage1WordsProgram base) ({exit_pc}) s\n"
            f"      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)\n"
            f"      (FlattenPost {pres} s lutBase outBase mask baseIdx written cap arr) := by\n"
        )
    # utf8_gt8
    return (
        f"/-- UTF-8 `> 8` structural-indices flatten (`{entry_pc}` to `{exit_pc}`):\n"
        f"    materializes `v14`/`v15` from `w26`, tests `≤ 4` per byte using precomputed\n"
        f"    `x11`/`x17`/`x15`, and dispatches to the fast or dense flatten path. -/\n"
        f"theorem {name} (base lutBase outBase mask : BitVec 64)\n"
        f"    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)\n"
        f"    (hrun : s.status = .Running) (hpc : s.pc = {entry_pc})\n"
        f"    (hx10 : s.readReg64 (.gpr 10#5) = mask)\n"
        f"    (hx11 : s.readReg64 (.gpr 11#5) = swarBytePopcnt mask)\n"
        f"    (hx17 : s.readReg64 (.gpr 17#5) = swarBytePopcnt mask * 0x0101010101010101#64)\n"
        f"    (hx15 : s.readReg64 (.gpr 15#5) = (swarBytePopcnt mask * 0x0101010101010101#64) >>> 56)\n"
        f"    (hx26 : (s.readReg64 (.gpr 26#5)).truncate 32 = baseIdx)\n"
        f"    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))\n"
        f"    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)\n"
        f"    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)\n"
        f"    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)\n"
        f"    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)\n"
        f"    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)\n"
        f"    (hx25 : s.readReg64 (.gpr 25#5) = 0x0303030303030303#64) :\n"
        f"    SepWP (stage1WordsProgram base) ({exit_pc}) s\n"
        f"      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)\n"
        f"      (FlattenPost {pres} s lutBase outBase mask baseIdx written cap arr) := by\n"
    )


def disp_script(site, trace=False):
    entry = site["disp_addr"]
    pres = site["pres"]
    dense_name = site["dense_name"]
    fast_name = site["fast_name"]
    L = []
    A = L.append

    if site["mode"] == "swar9":
        # 9-op SWAR popcount (+0x00..+0x20), then 3-op <= 4 test & b.ne (+0x24..+0x2c)
        for i in range(12):
            A(have_fetch(entry + 4 * i))
        A("  wp_sym_steps 9")
        A("  rw [swar_popcnt_eq_popcntWord]")
        A("  wp_sym_steps 3")
        hy = {28: "hx28", 27: "hx27", 30: "hx30", 20: "hx20", 29: "hx29", 25: "hx25"}
        vh = {14: "hv14", 15: "hv15"}
        fast_args = f"{N} {N} hle {N} {N} {N} hcap {N} {N} {N} {N} {N} {N} {N}"
    else:
        # utf8_gt8:
        #   +0x00   dup.4s v14, w26         (step_dup4s_val)
        #   +0x04   add w12, w26, #0x20     (1 symbolic)
        #   +0x08   dup.4s v15, w12         (step_dup4s_val)
        #   +0x0c .. +0x14   add x9, x11, x25; tst x9, #0x0808...; b.ne dense (3 symbolic)
        A("  rw [swarBytePopcnt_eq_popcntWord] at hx11 hx17 hx15")
        A(have_fetch(entry + 0x04))
        for i in range(3):
            A(have_fetch(entry + 0x0c + 4 * i))
        A(f"  refine step_dup4s_val (pc' := {pc(entry+4)}) (r := .gpr 26#5) (v := baseIdx) {N} {N} ({fetch(entry)}) rfl {N} (by pc4) ?_")
        A("  wp_sym_steps 1")
        A(f"  refine step_dup4s_val (pc' := {pc(entry+0xc)}) (r := .gpr 12#5) (v := baseIdx + 32#32) {N} {N} ({fetch(entry+8)}) rfl {N} (by pc4) ?_")
        A("  wp_sym_steps 3")
        hy = {28: "hx28", 27: "hx27", 30: "hx30", 20: "hx20", 25: "hx25"}
        vh = {}
        fast_args = f"{N} {N} hle {N} {N} {N} {N} hcap {N} {N} {N} {N} {N} {N}"

    if trace:
        A("  trace_state")
        A("  sorry")
        return "\n".join(L)

    A("  have hsw := swar_le4_check_iff (cnt8 (getByte8 mask 0)) (cnt8 (getByte8 mask 1))\n    (cnt8 (getByte8 mask 2)) (cnt8 (getByte8 mask 3)) (cnt8 (getByte8 mask 4))\n    (cnt8 (getByte8 mask 5)) (cnt8 (getByte8 mask 6)) (cnt8 (getByte8 mask 7))\n    (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _)")
    A("  refine SepWP.ite (State.pc_setPC _ _) (fun _ => ?_) (fun hc => ?_)")
    A(f"  · refine SepWP.mono ({dense_name} base lutBase outBase mask baseIdx written cap arr _\n      {N} {N} {N} {N} {N} hcap {N} {N}) ?_")
    A("    intro sf Pf _ _ hp")
    A(f"    refine FlattenPost.rebase (pres := {pres}) (fun h1 h2 => h1.trans h2) ?_ hp")
    A(f"    unfold {pres}")
    pres_block(L, pres, hy, vh)
    A("  · have hz := hsw.symm.trans (Decidable.not_not.mp hc)")
    A("    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz")
    A("    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hz")
    A("    have hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4 := by")
    A("      intro k")
    A("      match k with")
    for k in range(8):
        A(f"      | ⟨{k}, _⟩ => exact le4_of_cnt8 _ h{k}")
    A("      | ⟨n + 8, h⟩ => omega")
    A(f"    refine SepWP.mono ({fast_name} base lutBase outBase mask baseIdx written cap arr _\n      {fast_args}) ?_")
    A("    intro sf Pf _ _ hp")
    A(f"    refine FlattenPost.rebase (pres := {pres}) (fun h1 h2 => h1.trans h2) ?_ hp")
    A(f"    unfold {pres}")
    pres_block(L, pres, hy, vh)
    return "\n".join(L)


def theorem(site, **kw):
    return header(site) + disp_script(site, **kw) + "\n"
