import SimdJson.Proofs.Stage1Mid
import SimdJson.Proofs.Stage1AAsm
import SimdJson.Proofs.Bidir8Asm
import SimdJson.Proofs.FlattenAsm
import SimdJson.Proofs.SetupLoopAsm

/-!
# Mode 2 No-Backslash Iteration Chain

`utf8_mid_chain_spec`: from `base + 0x744` (Mode 2 two-mask Stage 1A, state `Utf8Mid … n`) to the
loop head / tail check of the next mode — Mode 2 with `LoopState .utf8 … (n + 1)`, or Mode 0
with `LoopState .nobs … (n + 1)` once the streak `x19` of pure-ASCII blocks has reached the
threshold:

`utf8_2mask_ring_spec` (`0x744 → 0x7fc`) → `utf8_stage1b_dispatch_spec` (`0x7fc →`
`utf8_flatten_gt8` / `0x830`) → `utf8_flatten_gt8_spec` or `utf8_flatten_le8_spec`
(`→ utf8_nobs_done`) → `utf8_nobs_done_stay_spec` or `utf8_nobs_done_switch_spec`.
-/

namespace SimdJson.Proofs.ChainUtf8

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Utf8State SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Final
open SimdJson.Proofs.Stage1Prog SimdJson.Proofs.Stage1Mid
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf FlattenPost Utf8FlattenPreserved
  utf8_flatten_gt8_spec)
open SimdJson.Proofs.SetupLoopAsm (utf8_nobs_done_stay_spec utf8_nobs_done_switch_spec
  Utf8DonePost Utf8ToMode0Post commonConsts_of_utf8DonePost commonConsts_of_utf8ToMode0Post
  utf8DoneGprs utf8ToMode0Gprs utf8ToMode0Vregs allVregs)
open SimdJson.Proofs.Stage1AAsm (keptGprs keptVregs utf8_2mask_ring_spec)
open SimdJson.Proofs.Bidir8Asm (dispatchKeptGprs flattenLe8KeptGprs bidirKeptVregs
  utf8_stage1b_dispatch_spec utf8_flatten_le8_spec)

/-- The two output-buffer predicates coincide. -/
theorem u32Buf_bridge (out : BitVec 64) (cap : Nat) (arr : Nat → BitVec 32) :
    Bidir8Asm.u32Buf out cap arr = FlattenAsm.u32Buf out cap arr := rfl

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

/-! ## Register-frame glue -/

private theorem utf8FlattenPreserved_frame {s sf : State} (h : Utf8FlattenPreserved s sf) :
    sf.sp = s.sp ∧ GprsEq flattenLe8KeptGprs s sf ∧ VregsEq bidirKeptVregs s sf := by
  obtain ⟨g0, g1, g16, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, gsp,
    v8, v9, v10, v11, v12, v13, v24, v25, v26, v27, v28, v29, v30, v31⟩ := h
  refine ⟨by simpa only [State.readReg64_sp] using gsp, ?_, ?_⟩
  · intro q hq
    simp only [flattenLe8KeptGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> assumption
  · intro i hi
    simp only [bidirKeptVregs, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> assumption

/-- Membership of a concrete GPR in one of the frame lists. -/
local macro "gmem" : tactic =>
  `(tactic| simp [keptGprs, flattenLe8KeptGprs, dispatchKeptGprs, utf8DoneGprs, utf8ToMode0Gprs,
      commonConstGprs])

private theorem le8_sub_dispatch : ∀ q ∈ flattenLe8KeptGprs, q ∈ dispatchKeptGprs := by
  intro q hq
  simp only [flattenLe8KeptGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> gmem

private theorem cc_sub_le8 : ∀ q ∈ commonConstGprs, q ∈ flattenLe8KeptGprs := by
  intro q hq
  simp only [commonConstGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> gmem

private theorem cc_sub_dispatch : ∀ q ∈ commonConstGprs, q ∈ dispatchKeptGprs := by
  intro q hq
  simp only [commonConstGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> gmem

private theorem ccv_sub_bidir : ∀ i ∈ commonConstVregs, i ∈ bidirKeptVregs := by decide

private theorem trunc_add64 (a : BitVec 64) :
    (a + 64#64).truncate 32 = a.truncate 32 + 64#32 := by
  bv_decide

/-! ## Common tail: `.Lutf8_nobs_done` and the invariant step -/

/-- From `.Lutf8_nobs_done` (state `s3`) after block `n` has been pushed (state `s1`, right after
    Stage 1A) and the popped mask flattened into `arr'`: stay in Mode 2, or return to Mode 0 if
    the streak has reached the threshold. -/
private theorem utf8_done_tail (base lut out bmap spv x18v thresh stay : BitVec 64)
    (s s1 s3 : State)
    (F : SepProp) (input : ByteArray) (n cap : Nat) (arr arr' : Nat → BitVec 32)
    (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64)
    (hmid : Utf8Mid input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64) (hn31 : 64 * (n + 1) ≤ 2 ^ 31)
    -- Stage 1A results (`s → s1`)
    (hx16_1 : s1.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + 1) % 4)))
    (hx21_1 : s1.readReg64 .x21 =
      encEsc (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.escaped)
    (hx22_1 : s1.readReg64 .x22 =
      encInStr (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.inString)
    (hx23_1 : s1.readReg64 .x23 =
      encScalar (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.prevWasScalar)
    (hc1 : CommonConsts lut s1) (hsp1 : s1.sp = s.sp)
    (hg1 : GprsEq keptGprs s s1) (hv1 : VregsEq keptVregs s s1)
    -- Stage 1B (`s1 → s3`)
    (hsp3 : s3.sp = s1.sp) (hg3 : GprsEq flattenLe8KeptGprs s1 s3)
    (hv3 : VregsEq bidirKeptVregs s1 s3)
    (hx2_3 : s3.readReg64 .x2 = out + BitVec.ofNat 64
      (4 * ((stage1Blocks input (n - 4)).1.length + (bitsOfU64 (r ⟨n % 4, by omega⟩)).length)))
    (hkeep : ∀ i, i < (stage1Blocks input (n - 4)).1.length → arr' i = arr i)
    (hemit : ∀ j (hj : j < (bitsOfU64 (r ⟨n % 4, by omega⟩)).length),
      arr' ((stage1Blocks input (n - 4)).1.length + j) =
        baseIdxOf n + BitVec.ofNat 32 ((bitsOfU64 (r ⟨n % 4, by omega⟩))[j]))
    (hpc3 : s3.pc = base + Stage1Labels.utf8_nobs_done) (hrun3 : s3.status = .Running) :
    SepWP (stage1WordsProgram base) (donePC base (utf8MidNext (s.readReg64 .x19) thresh) s) s3
      (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stay) ∗ F)
      (fun sf Pf => ∃ stay' : BitVec 64,
        (Pf ⊢ ((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 48#64) ↦₆₄ thresh) ∗
          ((spv + 56#64) ↦₆₄ stay') ∗ F) ∧
        LoopState (utf8MidNext (s.readReg64 .x19) thresh) input lut out bmap spv x18v thresh
          (n + 1) arr' bm (ringSet r ⟨n % 4, by omega⟩
            (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1) sf ∧
        sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x1 = s.readReg64 .x1) := by
  have g1 : ∀ q, q ∈ keptGprs → s1.readReg64 q = s.readReg64 q := hg1
  have v1 : ∀ i, i ∈ keptVregs → s1.readVReg128 i = s.readVReg128 i := hv1
  have g3 : ∀ q, q ∈ flattenLe8KeptGprs → s3.readReg64 q = s1.readReg64 q := hg3
  have v3 : ∀ i, i ∈ bidirKeptVregs → s3.readVReg128 i = s1.readVReg128 i := hv3
  have hx0 : s3.readReg64 .x0 = s.readReg64 .x0 :=
    (g3 _ (by gmem)).trans (g1 _ (by gmem))
  have hx1 : s3.readReg64 .x1 = s.readReg64 .x1 :=
    (g3 _ (by gmem)).trans (g1 _ (by gmem))
  have hx19 : s3.readReg64 .x19 = s.readReg64 .x19 :=
    (g3 _ (by gmem)).trans (g1 _ (by gmem))
  have hx26 : s3.readReg64 .x26 = BitVec.ofInt 64 (64 * (n : Int) - 256) :=
    ((g3 _ (by gmem)).trans (g1 _ (by gmem))).trans hmid.x26
  have hsp3' : s3.sp = spv := hsp3.trans (hsp1.trans hmid.core.sp)
  have hc3 : CommonConsts lut s3 :=
    hc1.of_frame (hg3.mono cc_sub_le8) (hv3.mono ccv_sub_bidir)
  have hbm : ∀ b, b < n + 1 → bm b = blockBsMask (blockBytes input b) := by
    intro b hb
    by_cases hbn : b = n
    · subst hbn; exact hmid.bmN
    · exact hmid.core.bmapWritten b (by omega)
  -- the mode-independent part of the invariant, for any exit state
  have core : ∀ sf : State, CommonConsts lut sf → sf.sp = s3.sp →
      (∀ q, q ∈ utf8ToMode0Gprs → sf.readReg64 q = s3.readReg64 q) →
      CoreState input lut out bmap spv x18v thresh (n + 1) arr' bm
        (ringSet r ⟨n % 4, by omega⟩
          (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1) sf := by
    intro sf hconsts hspf gf
    exact hmid.core.advance (sf := sf) (arr' := arr') (bm' := bm) rfl hconsts
      (hspf.trans hsp3')
      ((((gf _ (by gmem)).trans (g3 _ (by gmem))).trans (g1 _ (by gmem))).trans hmid.core.x18)
      hmid.core.threshLo hmid.core.threshHi
      (((gf _ (by gmem)).trans (g3 _ (by gmem))).trans hx21_1)
      (((gf _ (by gmem)).trans (g3 _ (by gmem))).trans hx22_1)
      (((gf _ (by gmem)).trans (g3 _ (by gmem))).trans hx23_1)
      (((gf _ (by gmem)).trans (g3 _ (by gmem))).trans hx16_1)
      ((gf _ (by gmem)).trans hx2_3) hkeep hemit hbm
  have keepV : ∀ i, i ∈ keptVregs → i ∈ bidirKeptVregs →
      s3.readVReg128 i = s.readVReg128 i := fun i h1 h3 => (v3 i h3).trans (v1 i h1)
  by_cases hth : thresh.toNat ≤ (s.readReg64 .x19).toNat
  · -- streak reached the threshold: return to Mode 0
    have hm : utf8MidNext (s.readReg64 .x19) thresh = .nobs := by
      unfold utf8MidNext; rw [if_pos hth]
    rw [hm]
    have h := utf8_nobs_done_switch_spec base s3 F spv bmap thresh stay hpc3 hrun3 hsp3' halign
      (by rw [hx19]; exact hth) (by rw [hx19]; have := hmid.x19; have := hmid.core.threshHi; omega)
    have htgt : (if (s3.readReg64 .x0).ult (s3.readReg64 .x1) then loopHeadPC base .nobs
        else tailCheckPC base .nobs) = donePC base .nobs s := by
      unfold donePC; rw [hx0, hx1]
    rw [htgt] at h
    refine SepWP.mono h ?_
    rintro sf Pf _ _ ⟨hdone, hent⟩
    have hconsts := commonConsts_of_utf8ToMode0Post hc3 hdone
    obtain ⟨f14, f15, f24, f30, f26, f19, hspf, hgf, hvf⟩ := hdone
    have gf : ∀ q, q ∈ utf8ToMode0Gprs → sf.readReg64 q = s3.readReg64 q := hgf
    have vf : ∀ i, i ∈ utf8ToMode0Vregs → sf.readVReg128 i = s3.readVReg128 i := hvf
    rw [hx26, mode2_x26_add64] at f14 f15 f26
    rw [mode2_x26_truncate_eq] at f14 f15
    rw [mode2_x26_asr3_add32 bmap (n + 1) hn31] at f26
    obtain ⟨b13, b14, b15⟩ := hmid.v13 hth
    refine ⟨s3.readReg64 .x0, hent, (core sf hconsts hspf gf).toLoopState ?_,
      (gf _ (by gmem)).trans hx0, (gf _ (by gmem)).trans hx1⟩
    refine ⟨?_, ?_, f30, f14, f15, f26, f19,
      stage1Blocks_escaped_of_nobs input n hmid.esc hmid.nobs, f24, ?_⟩
    · exact ((vf 11#5 (by decide)).trans (keepV 11#5 (by decide) (by decide))).trans hmid.v11
    · exact ((vf 29#5 (by decide)).trans (keepV 29#5 (by decide) (by decide))).trans hmid.v29
    · rw [(vf 12#5 (by decide)).trans (keepV 12#5 (by decide) (by decide)),
        (vf 13#5 (by decide)).trans (keepV 13#5 (by decide) (by decide))]
      exact utf8Inv_zero_of_deferred hmid.utf8 b13 b14 b15
  · -- stay in Mode 2
    have hm : utf8MidNext (s.readReg64 .x19) thresh = .utf8 := by
      unfold utf8MidNext; rw [if_neg hth]
    rw [hm]
    have h := utf8_nobs_done_stay_spec base s3
      (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 56#64) ↦₆₄ stay) ∗ F) spv thresh hpc3 hrun3 hsp3'
      halign (by rw [hx19]; omega) hmid.core.threshHi
    have htgt : (if (s3.readReg64 .x0).ult (s3.readReg64 .x1) then loopHeadPC base .utf8
        else tailCheckPC base .utf8) = donePC base .utf8 s := by
      unfold donePC; rw [hx0, hx1]
    rw [htgt] at h
    refine SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) (SepWP.mono h ?_)
    rintro sf Pf _ _ ⟨hdone, hent⟩
    have hconsts := commonConsts_of_utf8DonePost hc3 hdone
    obtain ⟨hx26f, hspf, hgf, hvf⟩ := hdone
    have gf : ∀ q, q ∈ utf8DoneGprs → sf.readReg64 q = s3.readReg64 q := hgf
    have vf : ∀ i, i ∈ allVregs → sf.readVReg128 i = s3.readVReg128 i := hvf
    have gf' : ∀ q, q ∈ utf8ToMode0Gprs → sf.readReg64 q = s3.readReg64 q := fun q hq =>
      gf q (by
        simp only [utf8ToMode0Gprs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> gmem)
    refine ⟨stay, Entails.trans hent (Entails.of_eq (by ac_rfl)),
      (core sf hconsts hspf gf').toLoopState ?_,
      (gf _ (by gmem)).trans hx0, (gf _ (by gmem)).trans hx1⟩
    refine ⟨?_, ?_, ?_, ?_, stage1Blocks_escaped_of_nobs input n hmid.esc hmid.nobs, ?_⟩
    · exact ((vf 11#5 (by decide)).trans (keepV 11#5 (by decide) (by decide))).trans hmid.v11
    · exact ((vf 29#5 (by decide)).trans (keepV 29#5 (by decide) (by decide))).trans hmid.v29
    · rw [hx26f, hx26, mode2_x26_add64]
    · rw [gf _ (by gmem), hx19]; omega
    · rw [(vf 12#5 (by decide)).trans (keepV 12#5 (by decide) (by decide)),
        (vf 13#5 (by decide)).trans (keepV 13#5 (by decide) (by decide)),
        (vf 30#5 (by decide)).trans (keepV 30#5 (by decide) (by decide))]
      exact hmid.utf8

/-! ## The chain -/

/-- **Mode 2 no-backslash iteration** (`base + 0x744` → loop head / tail check of the next
    mode). The bitmap word of block `n` has already been written (`Utf8Mid.bmN`). -/
theorem utf8_mid_chain_spec (base lut out bmap extra spv x18v thresh stay : BitVec 64)
    (s : State) (F : SepProp)
    (input : ByteArray) (n cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (r : Fin 4 → BitVec 64)
    (hpc : s.pc = base + 0x744#64) (hrun : s.status = .Running)
    (hmid : Utf8Mid input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64)
    (hn : n < numBlocks input) (hcap : input.size + 8 ≤ cap) (hn31 : 64 * (n + 1) ≤ 2 ^ 31) :
    SepWP (stage1WordsProgram base) (donePC base (utf8MidNext (s.readReg64 .x19) thresh) s) s
      (LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F)
      (IterPost (utf8MidNext (s.readReg64 .x19) thresh) input lut out bmap extra spv x18v n cap
        bcap F s) := by
  have hc := hmid.core
  have hx21 : s.readReg64 .x21 = 0#64 := by rw [hc.escaped, hmid.esc]; rfl
  have hi : n % 4 < 4 := Nat.mod_lt _ (by omega)
  have hcapf := flatten_cap input cap n hcap (by omega)
  rw [← hc.ring.peek] at hcapf
  have hx26t : (s.readReg64 .x26).truncate 32 = baseIdxOf n := by
    rw [hmid.x26]; exact mode2_x26_truncate_eq n
  -- memory the Stage 1A / 1B blocks do not touch: `G0` is never touched, the three cells are
  -- read (and `[sp + 56]` written) by `.Lutf8_nobs_done`
  generalize hG0 : (u64Buf bmap bcap bm ∗ extraMem extra bmap (firstBsUpTo input n) ∗
    ((spv + 40#64) ↦₆₄ extra) ∗ ((spv + 296#64) ↦₆₄ out) ∗ F) = G0
  have hmem : ∀ (R : Fin 4 → BitVec 64) (A : Nat → BitVec 32) (st : BitVec 64),
      LoopMem input lut out bmap extra spv cap bcap n A bm R thresh st ∗ F =
      ringMem spv R ∗ stage1LutMem lut ∗ u32Buf out cap A ∗
        (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ st) ∗
          G0) := by
    intro R A st; rw [← hG0]; unfold LoopMem s1xStack; ac_rfl
  rw [hmem]
  generalize hG : (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 48#64) ↦₆₄ thresh) ∗
    ((spv + 56#64) ↦₆₄ stay) ∗ G0) = G
  -- Stage 1A + ring swap
  have h1 := utf8_2mask_ring_spec base lut s (stage1LutMem lut ∗ u32Buf out cap arr ∗ G)
    (blockBytes input n) (stage1Blocks input n).2 spv r n hpc hrun hmid.cls hc.consts hmid.v29
    hmid.esc hmid.nobs hx21 hc.inString hc.prevWasScalar hc.ring.idx hc.sp halign
  refine SepWP.seq h1 ?_
  rintro s1 P1 hpc1 hrun1 ⟨⟨hx10_1, hx16_1, hx21_1, hx22_1, hx23_1, hc1, hsp1, hg1, hv1⟩, hent1⟩
  refine SepWP.weaken_pre hent1 ?_
  have g1 : ∀ q, q ∈ keptGprs → s1.readReg64 q = s.readReg64 q := hg1
  -- the common ending, from the state after the flatten
  have ending : ∀ (s3 : State) (arr' : Nat → BitVec 32),
      s3.sp = s1.sp → GprsEq flattenLe8KeptGprs s1 s3 → VregsEq bidirKeptVregs s1 s3 →
      s3.readReg64 .x2 = out + BitVec.ofNat 64 (4 * ((stage1Blocks input (n - 4)).1.length +
        (bitsOfU64 (r ⟨n % 4, hi⟩)).length)) →
      (∀ i, i < (stage1Blocks input (n - 4)).1.length → arr' i = arr i) →
      (∀ j (hj : j < (bitsOfU64 (r ⟨n % 4, hi⟩)).length),
        arr' ((stage1Blocks input (n - 4)).1.length + j) =
          baseIdxOf n + BitVec.ofNat 32 ((bitsOfU64 (r ⟨n % 4, hi⟩))[j])) →
      s3.pc = base + Stage1Labels.utf8_nobs_done → s3.status = .Running →
      SepWP (stage1WordsProgram base) (donePC base (utf8MidNext (s.readReg64 .x19) thresh) s) s3
        (ringMem spv (ringSet r ⟨n % 4, hi⟩
            (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1) ∗
          stage1LutMem lut ∗ u32Buf out cap arr' ∗ G)
        (IterPost (utf8MidNext (s.readReg64 .x19) thresh) input lut out bmap extra spv x18v n
          cap bcap F s) := by
    intro s3 arr' hsp3 hg3 hv3 hx2_3 hkeep hemit hpc3 hrun3
    have ht := SepWP.frame_post
      (F := ringMem spv (ringSet r ⟨n % 4, hi⟩
          (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1) ∗
        stage1LutMem lut ∗ u32Buf out cap arr')
      (utf8_done_tail base lut out bmap spv x18v thresh stay s s1 s3 G0 input n cap arr arr' bm r
        hmid halign hn31 hx16_1 hx21_1 hx22_1 hx23_1 hc1 hsp1 hg1 hv1 hsp3 hg3 hv3 hx2_3 hkeep
        hemit hpc3 hrun3)
    rw [← hG]
    refine SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) (SepWP.mono ht ?_)
    rintro sf Pf _ _ ⟨P4, rfl, stay', hent, hls, hf0, hf1⟩
    refine ⟨arr', bm, _, thresh, stay', ?_, hls, hf0, hf1⟩
    have hfb : LoopMem input lut out bmap extra spv cap bcap (n + 1) arr' bm
          (ringSet r ⟨n % 4, hi⟩
            (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1) thresh stay' ∗ F =
        LoopMem input lut out bmap extra spv cap bcap n arr' bm
          (ringSet r ⟨n % 4, hi⟩
            (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1) thresh stay' ∗ F := by
      unfold LoopMem; rw [firstBsUpTo_succ_of_nobs input n hmid.nobs]
    rw [hfb, hmem]
    exact Entails.trans (sepConj_mono_left hent) (Entails.of_eq (by ac_rfl))
  generalize hr' : ringSet r ⟨n % 4, hi⟩
    (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1 = r' at ending ⊢
  -- Stage 1B dispatch
  have h2 := utf8_stage1b_dispatch_spec base (r ⟨n % 4, hi⟩) s1
    (ringMem spv r' ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ G) hpc1 hrun1 hx10_1 hc1.x29
  by_cases hgt : 8 < (bitsOfU64 (r ⟨n % 4, hi⟩)).length
  · -- more than 8 bits: LUT flatten
    rw [if_pos hgt] at h2
    refine SepWP.seq h2 ?_
    rintro s2 P2 hpc2 hrun2 ⟨rfl, hx10_2, hx11_2, hx17_2, hx15_2, _, hsp2, hg2, hv2⟩
    have g2 : ∀ q, q ∈ dispatchKeptGprs → s2.readReg64 q = s1.readReg64 q := hg2
    have hc2 : CommonConsts lut s2 := hc1.of_frame (hg2.mono cc_sub_dispatch)
      (hv2.mono ccv_sub_bidir)
    have hx26_2 : (s2.readReg64 .x26).truncate 32 = baseIdxOf n := by
      rw [g2 _ (by gmem), g1 _ (by gmem)]; exact hx26t
    have hx2_2 : s2.readReg64 .x2 = out + BitVec.ofNat 64
        (4 * (stage1Blocks input (n - 4)).1.length) := by
      rw [g2 _ (by gmem), g1 _ (by gmem)]; exact hc.x2
    have hfl := SepWP.frame_post (F := ringMem spv r' ∗ G)
      (utf8_flatten_gt8_spec base lut out (r ⟨n % 4, hi⟩) (baseIdxOf n)
        (stage1Blocks input (n - 4)).1.length cap arr s2 hrun2 hpc2 hx10_2 hx11_2 hx17_2 hx15_2
        hx26_2 hx2_2 hcapf hc2.x28 hc2.x27 hc2.x30 hc2.x20 hc2.x25)
    have heq : ringMem spv r' ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ G =
        (stage1LutMem lut ∗ u32Buf out cap arr) ∗ (ringMem spv r' ∗ G) := by ac_rfl
    rw [heq]
    refine SepWP.seq hfl ?_
    rintro s3 P3 hpc3 hrun3 ⟨P4, rfl, arr', rfl, hkeep, hemit, hx2_3, hpres⟩
    obtain ⟨hsp3, hg3, hv3⟩ := utf8FlattenPreserved_frame hpres
    have heq2 : (stage1LutMem lut ∗ u32Buf out cap arr') ∗ (ringMem spv r' ∗ G) =
        ringMem spv r' ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗ G := by ac_rfl
    rw [heq2]
    exact ending s3 arr' (hsp3.trans hsp2) ((hg2.mono le8_sub_dispatch).trans hg3)
      (hv2.trans hv3) hx2_3 hkeep hemit hpc3 hrun3
  · -- at most 8 bits: bidirectional scalar flatten
    rw [if_neg hgt] at h2
    refine SepWP.seq h2 ?_
    rintro s2 P2 hpc2 hrun2 ⟨rfl, hx10_2, _, _, _, hx15_2, hsp2, hg2, hv2⟩
    have g2 : ∀ q, q ∈ dispatchKeptGprs → s2.readReg64 q = s1.readReg64 q := hg2
    have hx26_2 : (s2.readReg64 .x26).truncate 32 = baseIdxOf n := by
      rw [g2 _ (by gmem), g1 _ (by gmem)]; exact hx26t
    have hx2_2 : s2.readReg64 .x2 = out + BitVec.ofNat 64
        (4 * (stage1Blocks input (n - 4)).1.length) := by
      rw [g2 _ (by gmem), g1 _ (by gmem)]; exact hc.x2
    have hfl := utf8_flatten_le8_spec base out (r ⟨n % 4, hi⟩) (baseIdxOf n)
      (stage1Blocks input (n - 4)).1.length cap arr s2 (ringMem spv r' ∗ stage1LutMem lut ∗ G)
      hpc2 hrun2 hx10_2 hx15_2 (by omega) hx26_2 hx2_2 (by omega)
    have heq : ringMem spv r' ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ G =
        (ringMem spv r' ∗ stage1LutMem lut ∗ G) ∗ Bidir8Asm.u32Buf out cap arr := by
      rw [u32Buf_bridge]; ac_rfl
    rw [heq]
    refine SepWP.seq hfl ?_
    rintro s3 P3 hpc3 hrun3 ⟨arr', rfl, hkeep, hemit, hx2_3, hsp3, hg3, hv3⟩
    have heq2 : (ringMem spv r' ∗ stage1LutMem lut ∗ G) ∗ Bidir8Asm.u32Buf out cap arr' =
        ringMem spv r' ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗ G := by
      rw [u32Buf_bridge]; ac_rfl
    rw [heq2]
    exact ending s3 arr' (hsp3.trans hsp2) ((hg2.mono le8_sub_dispatch).trans hg3)
      (hv2.trans hv3) hx2_3 hkeep hemit hpc3 hrun3

end SimdJson.Proofs.ChainUtf8
