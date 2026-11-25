import SimdJson.Proofs.Stage1Mid
import SimdJson.Proofs.Stage1AAsm
import SimdJson.Proofs.SetupLoopAsm

/-!
# Mode 0 Iteration Without a Mode Switch

`nobs_mid_chain_spec`: from `.Lnobs_2mask` (block `n` is ASCII without backslash, class bytes in
`v16..v19`) to the Mode 0 loop head / tail check. Chains

1. `Stage1AAsm.nobs_2mask_ring_spec` (bitmap word := 0, 2-mask Stage 1A + ring swap,
   `nobs_2mask → base + 0x2d8`),
2. `FlattenAsm.nobs_flatten_spec` (flatten the popped mask at `baseIdxOf n`, ring and `F` framed),
3. `SetupLoopAsm.nobs_flatten_done_spec` (`v14`/`v15` += 64, loop or exit),

then advances `CoreState` and re-establishes `ModeInv .nobs input (n + 1)`.
-/

namespace SimdJson.Proofs.ChainNobs

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Utf8State SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Final
open SimdJson.Proofs.Stage1Prog SimdJson.Proofs.Stage1Mid
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf FlattenPost Stage1BPreserved
  nobs_flatten_spec)
open SimdJson.Proofs.Stage1AAsm (nobs_2mask_ring_spec keptGprsNo26 keptVregs)
open SimdJson.Proofs.SetupLoopAsm (nobs_flatten_done_spec NobsDonePost IdxBump IdxFrame
  IdxBump.splat commonConsts_of_idxFrame)

section Frame

attribute [local semireducible] SepWP

/-- Frame rule for an arbitrary postcondition. -/
private theorem SepWP.frame_post {prog : Program} {target_pc : BitVec 64} {s : State}
    {P F : SepProp} {post : State → SepProp → Prop}
    (h : SepWP prog target_pc s P post) :
    SepWP prog target_pc s (P ∗ F) (fun sf Pf => ∃ P1 : SepProp, Pf = (P1 ∗ F) ∧ post sf P1) := by
  intro R hm
  rw [sepConj_assoc] at hm
  refine reaches_pc_mono (h (F ∗ R) hm) ?_
    (fun sf _ ho => False.elim (not_satisfies_false_sepConj ho))
  rintro sf _ _ ⟨P1, hmf, hp⟩
  rw [← sepConj_assoc] at hmf
  exact ⟨P1 ∗ F, hmf, P1, rfl, hp⟩

end Frame

/-- The flatten preserves the loop-invariant constants. -/
private theorem commonConsts_of_stage1B {lut : BitVec 64} {s sf : State}
    (h : CommonConsts lut s) (hp : Stage1BPreserved s sf) : CommonConsts lut sf := by
  obtain ⟨_, _, _, _, _, p20, _, _, _, _, p25, _, p27, p28, p29, p30, _, v8, v9, v10, _, _, _,
    _, _, v24, v25, v26, v27, v28, _, _, v31⟩ := hp
  exact ⟨v8.trans h.v8, v9.trans h.v9, v10.trans h.v10, v24.trans h.v24, v25.trans h.v25,
    v26.trans h.v26, v27.trans h.v27, v28.trans h.v28, v31.trans h.v31, p25.trans h.x25,
    p29.trans h.x29, p28.trans h.x28, p27.trans h.x27, p30.trans h.x30, p20.trans h.x20⟩

/-- **Mode 0, no switch** (`.Lnobs_2mask` → Mode 0 loop head if `x0 <u x1`, else tail check):
    bitmap word `n` := 0, 2-mask Stage 1A of block `n` + ring swap, flatten of the popped slot,
    index bump. -/
theorem nobs_mid_chain_spec (base lut out bmap extra spv x18v thresh stay : BitVec 64)
    (s : State) (F : SepProp)
    (input : ByteArray) (n cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (r : Fin 4 → BitVec 64)
    (hpc : s.pc = base + Stage1Labels.nobs_2mask) (hrun : s.status = .Running)
    (hmid : NobsMid input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64)
    (hn : n < numBlocks input) (hcap : input.size + 8 ≤ cap) (hbcap : n < bcap) :
    SepWP (stage1WordsProgram base) (donePC base .nobs s) s
      (LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F)
      (IterPost .nobs input lut out bmap extra spv x18v n cap bcap F s) := by
  have hc := hmid.core
  obtain ⟨m11, m29, m30, m14, m15, m26, m19, mesc, m24, mu⟩ := hmid.mode
  have hx21 : s.readReg64 .x21 = 0#64 := by rw [hc.escaped, mesc]; rfl
  -- everything the Stage 1A / flatten blocks do not touch
  generalize hG : (u64BufRest bmap bcap n bm ∗ extraMem extra bmap (firstBsUpTo input n) ∗
    s1xStack spv bmap extra thresh stay out ∗ F) = G
  have hpre : LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F =
      ringMem spv r ∗ ((bmap + BitVec.ofNat 64 (8 * n)) ↦₆₄ bm n) ∗
        (stage1LutMem lut ∗ u32Buf out cap arr ∗ G) := by
    rw [← hG]; unfold LoopMem; rw [u64Buf_focus bmap bcap n bm hbcap]; ac_rfl
  rw [hpre]
  -- 1. bitmap store + Stage 1A + ring swap
  refine SepWP.seq (nobs_2mask_ring_spec base lut s (stage1LutMem lut ∗ u32Buf out cap arr ∗ G)
    (blockBytes input n) (stage1Blocks input n).2 spv (bmap + BitVec.ofNat 64 (8 * n)) (bm n) r n
    hpc hrun hmid.cls hc.consts m29 mesc hmid.nobs hx21 hc.inString hc.prevWasScalar m26
    hc.ring.idx hc.sp halign) ?_
  rintro s1 P1 hpc1 hrun1 ⟨⟨f10, f16, f21, f22, f23, f26, fc, fsp, fg, fv⟩, hent1⟩
  have g1 : ∀ q, q ∈ keptGprsNo26 → s1.readReg64 q = s.readReg64 q := fg
  have v1 : ∀ i, i ∈ keptVregs → s1.readVReg128 i = s.readVReg128 i := fv
  -- 2. flatten the popped slot, everything else framed
  have hi : n % 4 < 4 := Nat.mod_lt _ (by omega)
  have hcapf := flatten_cap input cap n hcap (by omega)
  rw [← hc.ring.peek] at hcapf
  generalize hR : (ringMem spv (ringSet r ⟨n % 4, hi⟩ (stage1BlockStep (blockBytes input n)
      (stage1Blocks input n).2).1) ∗ ((bmap + BitVec.ofNat 64 (8 * n)) ↦₆₄ 0#64) ∗ G) = R at *
  have hfl := SepWP.frame_post (F := R)
    (nobs_flatten_spec base lut out (r ⟨n % 4, hi⟩) (baseIdxOf n)
      (stage1Blocks input (n - 4)).1.length cap arr s1 hrun1 hpc1 f10
      ((g1 .x2 (by simp [keptGprsNo26])).trans hc.x2) hcapf
      ((v1 14#5 (by decide)).trans m14) ((v1 15#5 (by decide)).trans m15)
      fc.x28 fc.x27 fc.x30 fc.x20 fc.x29 fc.x25)
  have heq1 : ringMem spv (ringSet r ⟨n % 4, hi⟩ (stage1BlockStep (blockBytes input n)
        (stage1Blocks input n).2).1) ∗ ((bmap + BitVec.ofNat 64 (8 * n)) ↦₆₄ 0#64) ∗
        (stage1LutMem lut ∗ u32Buf out cap arr ∗ G) =
      (stage1LutMem lut ∗ u32Buf out cap arr) ∗ R := by rw [← hR]; ac_rfl
  refine SepWP.weaken_pre (heq1 ▸ hent1) ?_
  refine SepWP.seq hfl ?_
  rintro s2 P2 hpc2 hrun2 ⟨Pa, rfl, arr', rfl, hkeep, hemit, hx2n, hpres⟩
  have hc2 : CommonConsts lut s2 := commonConsts_of_stage1B fc hpres
  obtain ⟨p0, p1, p16, p18, p19, _, p21, p22, p23, p24, _, p26, _, _, _, _, psp, _, _, _, p11,
    p12, p13, p14, p15, _, _, _, _, _, p29, p30, _⟩ := hpres
  have hx0 : s2.readReg64 .x0 = s.readReg64 .x0 := p0.trans (g1 .x0 (by simp [keptGprsNo26]))
  have hx1 : s2.readReg64 .x1 = s.readReg64 .x1 := p1.trans (g1 .x1 (by simp [keptGprsNo26]))
  -- 3. loop tail
  have ht := nobs_flatten_done_spec base s2 ((stage1LutMem lut ∗ u32Buf out cap arr') ∗ R)
    hpc2 hrun2
  have htgt : (if (s2.readReg64 .x0).ult (s2.readReg64 .x1) then loopHeadPC base .nobs
      else tailCheckPC base .nobs) = donePC base .nobs s := by
    unfold donePC; rw [hx0, hx1]
  rw [htgt] at ht
  refine SepWP.mono ht ?_
  rintro sf Pf _ _ ⟨⟨hbump, hidx⟩, hentf⟩
  have hcf : CommonConsts lut sf := commonConsts_of_idxFrame hc2 hidx
  obtain ⟨hspf, hgf, hvf⟩ := hidx
  have gf : ∀ q, q ∈ SetupLoopAsm.allGprs → sf.readReg64 q = s2.readReg64 q := hgf
  have vf : ∀ i, i ∈ SetupLoopAsm.idxKeepVregs → sf.readVReg128 i = s2.readVReg128 i := hvf
  have hbm0 : (0#64 : BitVec 64) = blockBsMask (blockBytes input n) :=
    ((Stage1AAsm.blockBsMask_eq_zero_iff _).mpr hmid.nobs).symm
  have heq2 : (stage1LutMem lut ∗ u32Buf out cap arr') ∗ R =
      LoopMem input lut out bmap extra spv cap bcap (n + 1) arr' (u64Set bm n 0#64)
        (ringSet r ⟨n % 4, hi⟩ (stage1BlockStep (blockBytes input n)
          (stage1Blocks input n).2).1) thresh stay ∗ F := by
    rw [← hR, ← hG]; unfold LoopMem
    rw [firstBsUpTo_succ_of_nobs input n hmid.nobs, ← u64Buf_unfocus bmap bcap n bm 0#64 hbcap]
    ac_rfl
  have hx0f : sf.readReg64 .x0 = s.readReg64 .x0 :=
    (gf .x0 (by simp [SetupLoopAsm.allGprs])).trans hx0
  have hx1f : sf.readReg64 .x1 = s.readReg64 .x1 :=
    (gf .x1 (by simp [SetupLoopAsm.allGprs])).trans hx1
  refine ⟨arr', u64Set bm n 0#64, _, thresh, stay, heq2 ▸ hentf, ?_, hx0f, hx1f⟩
  -- index vectors
  have h14 : s2.readVReg128 14#5 = splat32 (baseIdxOf n) :=
    (p14.trans (v1 14#5 (by decide))).trans m14
  have h15 : s2.readVReg128 15#5 = splat32 (baseIdxOf n + 32#32) :=
    (p15.trans (v1 15#5 (by decide))).trans m15
  have h30 : s2.readVReg128 30#5 = splat32 64#32 :=
    (p30.trans (v1 30#5 (by decide))).trans m30
  obtain ⟨f14, f15⟩ := hbump.splat h30 h14 h15
  rw [← baseIdxOf_succ] at f14 f15
  have hsp2 : s2.sp = s.sp := by
    have := psp
    simp only [State.readReg64_sp] at this
    exact this.trans fsp
  have hmode : ModeInv .nobs input bmap (n + 1) thresh sf := by
    refine ⟨?_, ?_, ?_, f14, f15, ?_, ?_, stage1Blocks_escaped_of_nobs input n mesc hmid.nobs,
      ?_, ?_⟩
    · exact ((vf 11#5 (by decide)).trans p11).trans ((v1 11#5 (by decide)).trans m11)
    · exact ((vf 29#5 (by decide)).trans p29).trans ((v1 29#5 (by decide)).trans m29)
    · exact ((vf 30#5 (by decide)).trans p30).trans ((v1 30#5 (by decide)).trans m30)
    · rw [(gf .x26 (by simp [SetupLoopAsm.allGprs])).trans p26, f26]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · exact ((gf .x19 (by simp [SetupLoopAsm.allGprs])).trans p19).trans
        ((g1 .x19 (by simp [keptGprsNo26])).trans m19)
    · exact ((gf .x24 (by simp [SetupLoopAsm.allGprs])).trans p24).trans
        ((g1 .x24 (by simp [keptGprsNo26])).trans m24)
    · rw [blocksList_succ, (vf 12#5 (by decide)).trans p12, (vf 13#5 (by decide)).trans p13,
        v1 12#5 (by decide), v1 13#5 (by decide)]
      exact utf8Inv_fast _ mu ((hasNonAscii_eq_false_iff _).mp hmid.ascii) (by decide)
  refine (hc.advance (arr' := arr') (bm' := u64Set bm n 0#64) (mask := r ⟨n % 4, hi⟩) rfl hcf
    (hspf.trans (hsp2.trans hc.sp))
    (((gf .x18 (by simp [SetupLoopAsm.allGprs])).trans p18).trans
      ((g1 .x18 (by simp [keptGprsNo26])).trans hc.x18))
    hc.threshLo hc.threshHi
    (((gf .x21 (by simp [SetupLoopAsm.allGprs])).trans p21).trans f21)
    (((gf .x22 (by simp [SetupLoopAsm.allGprs])).trans p22).trans f22)
    (((gf .x23 (by simp [SetupLoopAsm.allGprs])).trans p23).trans f23)
    (((gf .x16 (by simp [SetupLoopAsm.allGprs])).trans p16).trans f16)
    ((gf .x2 (by simp [SetupLoopAsm.allGprs])).trans hx2n) hkeep hemit
    (bmapWritten_step hc.bmapWritten hbm0)).toLoopState hmode

end SimdJson.Proofs.ChainNobs
