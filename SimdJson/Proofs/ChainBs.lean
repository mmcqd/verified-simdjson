import SimdJson.Proofs.Stage1Mid
import SimdJson.Proofs.Stage1AAsm
import SimdJson.Proofs.FlattenAsm
import SimdJson.Proofs.SetupLoopAsm
import SimdJson.Proofs.Utf8Asm

/-!
# One Mode 1 (backslash) Iteration of `_simdjson_stage1_lut`

* `bs_mid_chain_spec`: `.Lbs_3mask` (`BsMid`) → loop head / tail check of the next mode: 3-mask
  Stage 1A with bitmap store, streak update and ring swap (`bs_3mask_ring_spec`), flatten of the
  popped mask (`bs_flatten_spec`), index bump and either the Mode 1 loop test
  (`bs_flatten_done_stay_spec`) or, once the streak reaches the threshold, the return to Mode 0
  (`bs_flatten_done_switch_spec`).
* `process_bs_spec`: `.Lprocess_bs` (raw block bytes in `v0..v3`, `LoopState .bs`) → Mode 1 loop
  head / tail check: nibble split + UTF-8 (`bs_utf8_step_spec`), classification (`bs_cls_spec`),
  then `bs_mid_chain_spec`.
-/

namespace SimdJson.Proofs.ChainBs

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Utf8State SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Final
open SimdJson.Proofs.Stage1Prog SimdJson.Proofs.Stage1Mid
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf FlattenPost Stage1BPreserved bs_flatten_spec)
open SimdJson.Proofs.SetupLoopAsm (bs_flatten_done_stay_spec bs_flatten_done_switch_spec
  BsDonePost BsToMode0Post IdxBump IdxFrame idxKeepVregs IdxBump.splat)
open SimdJson.Proofs.Stage1AAsm (keptGprsBs keptVregs upperVregs bs_3mask_ring_spec bs_cls_spec)
open SimdJson.Proofs.Utf8Asm (bs_utf8_step_spec BsUtf8Frame bsUtf8KeptGprs bsUtf8KeptVregs)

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

/-- GPRs preserved by the Stage 1B flatten (`Stage1BPreserved`). -/
private def s1bGprs : List Reg :=
  [.x0, .x1, .x16, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- SIMD registers preserved by the Stage 1B flatten (`Stage1BPreserved`). -/
private def s1bVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

private theorem s1b_gprs {s sf : State} (h : Stage1BPreserved s sf) : GprsEq s1bGprs s sf := by
  obtain ⟨a0, a1, a16, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, -⟩ := h
  intro q hq
  simp only [s1bGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> assumption

private theorem s1b_vregs {s sf : State} (h : Stage1BPreserved s sf) : VregsEq s1bVregs s sf := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, b8, b9, b10, b11, b12, b13, b14, b15,
    b24, b25, b26, b27, b28, b29, b30, b31⟩ := h
  intro i hi
  simp only [s1bVregs, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> assumption

private theorem s1b_sub_all : ∀ q ∈ s1bGprs, q ∈ SetupLoopAsm.allGprs := by
  intro q hq
  simp only [s1bGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [SetupLoopAsm.allGprs]

private theorem s1b_sp {s sf : State} (h : Stage1BPreserved s sf) : sf.sp = s.sp := by
  have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simpa only [State.readReg64_sp] using this

/-- Registers every `.Lbs_flatten_done` exit leaves alone and the loop invariant reads. -/
private def finG : List Reg :=
  [.x0, .x1, .x2, .x16, .x18, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

private def finV : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 12#5, 13#5, 24#5, 25#5, 26#5, 27#5, 28#5, 31#5]

private theorem finG_sub_done : ∀ q ∈ finG, q ∈ SetupLoopAsm.bsDoneGprs := by
  intro q hq
  simp only [finG, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [SetupLoopAsm.bsDoneGprs]

private theorem finG_sub_switch : ∀ q ∈ finG, q ∈ SetupLoopAsm.bsToMode0Gprs := by
  intro q hq
  simp only [finG, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [SetupLoopAsm.bsToMode0Gprs]

private theorem finG_sub_s1b : ∀ q ∈ finG, q ∈ s1bGprs ∨ q = .x2 := by
  intro q hq
  simp only [finG, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp [s1bGprs]

/-! ## The Mode 1 back half -/

/-- **Mode 1 back half** (`.Lbs_3mask` → loop head / tail check of the next mode): bitmap word
    `n` := backslash mask, 3-mask Stage 1A of block `n` with streak update and ring push/pop,
    flatten of the popped mask at `baseIdxOf n`, `v14`/`v15` bump, then either stay in Mode 1 or
    (streak ≥ threshold) return to Mode 0. `bs_start` has already been published, so the
    `extra` struct holds `firstBsUpTo input (n + 1)` throughout. -/
theorem bs_mid_chain_spec (base lut out bmap extra spv x18v thresh stay : BitVec 64)
    (s : State) (F : SepProp)
    (input : ByteArray) (n cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (r : Fin 4 → BitVec 64)
    (hpc : s.pc = base + Stage1Labels.bs_3mask) (hrun : s.status = .Running)
    (hmid : BsMid input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64)
    (hn : n < numBlocks input) (hcap : input.size + 8 ≤ cap) (hbcap : n < bcap) :
    SepWP (stage1WordsProgram base)
      (donePC base (bsMidNext (blockBytes input n) (stage1Blocks input (n + 1)).2.escaped
        (s.readReg64 .x19) thresh) s) s
      (LoopMem input lut out bmap extra spv cap bcap (n + 1) arr bm r thresh stay ∗ F)
      (IterPost (bsMidNext (blockBytes input n) (stage1Blocks input (n + 1)).2.escaped
        (s.readReg64 .x19) thresh) input lut out bmap extra spv x18v n cap bcap F s) := by
  have hc := hmid.core
  have hescA : (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.escaped =
      (stage1Blocks input (n + 1)).2.escaped := by rw [stage1Blocks_succ_state]
  generalize hm' : bsMidNext (blockBytes input n) (stage1Blocks input (n + 1)).2.escaped
    (s.readReg64 .x19) thresh = m'
  have hi : n % 4 < 4 := Nat.mod_lt _ (by omega)
  -- everything the Stage 1A / flatten / loop-tail blocks do not touch
  generalize hG : (u64BufRest bmap bcap n bm ∗ extraMem extra bmap (firstBsUpTo input (n + 1)) ∗
    ((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗ ((spv + 296#64) ↦₆₄ out) ∗ F) = G
  have hpre : LoopMem input lut out bmap extra spv cap bcap (n + 1) arr bm r thresh stay ∗ F =
      ringMem spv r ∗ ((bmap + BitVec.ofNat 64 (8 * n)) ↦₆₄ bm n) ∗
        (stage1LutMem lut ∗ u32Buf out cap arr ∗ ((spv + 48#64) ↦₆₄ thresh) ∗
          ((spv + 56#64) ↦₆₄ stay) ∗ G) := by
    rw [← hG]; unfold LoopMem s1xStack; rw [u64Buf_focus bmap bcap n bm hbcap]; ac_rfl
  rw [hpre]
  -- 1. bitmap store + 3-mask Stage 1A + ring swap
  refine SepWP.seq (bs_3mask_ring_spec base lut s
    (stage1LutMem lut ∗ u32Buf out cap arr ∗ ((spv + 48#64) ↦₆₄ thresh) ∗
      ((spv + 56#64) ↦₆₄ stay) ∗ G)
    (blockBytes input n) (stage1Blocks input n).2 spv (bmap + BitVec.ofNat 64 (8 * n)) (bm n) r n
    hpc hrun hmid.cls hc.consts hmid.v29 hmid.v30 hc.escaped hc.inString hc.prevWasScalar
    hmid.x26 hc.ring.idx hc.sp halign) ?_
  rintro sm Pm hpcm hrunm ⟨⟨m10, m16, m21, m22, m23, m26, m19, mconsts, msp, mg, mv⟩, hentm⟩
  rw [hescA] at m19
  have gm : ∀ q, q ∈ keptGprsBs → sm.readReg64 q = s.readReg64 q := mg
  have vm : ∀ i, i ∈ keptVregs → sm.readVReg128 i = s.readVReg128 i := mv
  -- 2. flatten the popped mask, framing everything else
  have hcapf := flatten_cap input cap n hcap (by omega)
  rw [← hc.ring.peek] at hcapf
  generalize hR : (ringMem spv (ringSet r ⟨n % 4, hi⟩ (stage1BlockStep (blockBytes input n)
      (stage1Blocks input n).2).1) ∗
      ((bmap + BitVec.ofNat 64 (8 * n)) ↦₆₄ blockBsMask (blockBytes input n)) ∗ G) = R at *
  have hfl := SepWP.frame_post
    (F := ((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stay) ∗ R)
    (bs_flatten_spec base lut out (r ⟨n % 4, hi⟩) (baseIdxOf n)
      (stage1Blocks input (n - 4)).1.length cap arr sm hrunm hpcm m10
      ((gm .x2 (by simp [keptGprsBs])).trans hc.x2) hcapf
      ((vm 14#5 (by decide)).trans hmid.v14) ((vm 15#5 (by decide)).trans hmid.v15)
      mconsts.x28 mconsts.x27 mconsts.x30 mconsts.x20 mconsts.x29 mconsts.x25)
  have heq1 : ringMem spv (ringSet r ⟨n % 4, hi⟩ (stage1BlockStep (blockBytes input n)
        (stage1Blocks input n).2).1) ∗
        ((bmap + BitVec.ofNat 64 (8 * n)) ↦₆₄ blockBsMask (blockBytes input n)) ∗
        (stage1LutMem lut ∗ u32Buf out cap arr ∗ ((spv + 48#64) ↦₆₄ thresh) ∗
          ((spv + 56#64) ↦₆₄ stay) ∗ G) =
      (stage1LutMem lut ∗ u32Buf out cap arr) ∗
        (((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stay) ∗ R) := by rw [← hR]; ac_rfl
  refine SepWP.weaken_pre (heq1 ▸ hentm) ?_
  refine SepWP.seq hfl ?_
  rintro sn Pn hpcn hrunn ⟨P1, rfl, arr', rfl, hkeep, hemit, hx2n, hpres⟩
  have gn : ∀ q, q ∈ s1bGprs → sn.readReg64 q = sm.readReg64 q := s1b_gprs hpres
  have vn : ∀ i, i ∈ s1bVregs → sn.readVReg128 i = sm.readVReg128 i := s1b_vregs hpres
  have hspn : sn.sp = s.sp := (s1b_sp hpres).trans msp
  have hx0n : sn.readReg64 .x0 = s.readReg64 .x0 :=
    (gn .x0 (by simp [s1bGprs])).trans (gm .x0 (by simp [keptGprsBs]))
  have hx1n : sn.readReg64 .x1 = s.readReg64 .x1 :=
    (gn .x1 (by simp [s1bGprs])).trans (gm .x1 (by simp [keptGprsBs]))
  have hx19n : sn.readReg64 .x19 =
      (if hasBackslash (blockBytes input n) = false ∧
          (stage1Blocks input (n + 1)).2.escaped = false
        then s.readReg64 .x19 + 1#64 else 0#64) := (gn .x19 (by simp [s1bGprs])).trans m19
  have h11n : sn.readVReg128 11#5 = splat32 64#32 :=
    ((vn 11#5 (by decide)).trans (vm 11#5 (by decide))).trans hmid.v11
  have hbmN : ∀ b, b < n + 1 →
      u64Set bm n (blockBsMask (blockBytes input n)) b = blockBsMask (blockBytes input b) :=
    bmapWritten_step hc.bmapWritten rfl
  -- what any exit of `.Lbs_flatten_done` re-establishes
  have fin : ∀ sf : State, sf.sp = sn.sp →
      (∀ q, q ∈ finG → sf.readReg64 q = sn.readReg64 q) →
      (∀ i, i ∈ finV → sf.readVReg128 i = sn.readVReg128 i) →
      IdxBump (sn.readVReg128 11#5) sn sf →
      CoreState input lut out bmap spv x18v thresh (n + 1) arr'
        (u64Set bm n (blockBsMask (blockBytes input n)))
        (ringSet r ⟨n % 4, hi⟩ (stage1BlockStep (blockBytes input n)
          (stage1Blocks input n).2).1) sf ∧
      sf.readVReg128 14#5 = splat32 (baseIdxOf (n + 1)) ∧
      sf.readVReg128 15#5 = splat32 (baseIdxOf (n + 1) + 32#32) ∧
      sf.readReg64 .x26 = bmap + BitVec.ofNat 64 (8 * (n + 1)) ∧
      Utf8Inv (blocksList input (n + 1)) (sf.readVReg128 12#5) (sf.readVReg128 13#5)
        (s.readReg64 .x24) ∧
      sf.readReg64 .x24 = s.readReg64 .x24 ∧
      sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x1 = s.readReg64 .x1 := by
    intro sf hspf gf vf hbump
    -- registers written by Stage 1A, carried through the flatten and the tail
    have SN : ∀ q, q ∈ finG → q ∈ s1bGprs → sf.readReg64 q = sm.readReg64 q :=
      fun q h1 h2 => (gf q h1).trans (gn q h2)
    have VN : ∀ i, i ∈ finV → sf.readVReg128 i = s.readVReg128 i := fun i hi =>
      ((vf i hi).trans (vn i (by revert i; decide))).trans (vm i (by revert i; decide))
    have hconsts : CommonConsts lut sf :=
      mconsts.of_frame (fun q hq => SN q (by
          simp only [commonConstGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [finG]) (by
          simp only [commonConstGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [s1bGprs]))
        (fun i hi => (vf i (by revert i; decide)).trans (vn i (by revert i; decide)))
    have h14n : sn.readVReg128 14#5 = splat32 (baseIdxOf n) :=
      ((vn 14#5 (by decide)).trans (vm 14#5 (by decide))).trans hmid.v14
    have h15n : sn.readVReg128 15#5 = splat32 (baseIdxOf n + 32#32) :=
      ((vn 15#5 (by decide)).trans (vm 15#5 (by decide))).trans hmid.v15
    obtain ⟨f14, f15⟩ := hbump.splat h11n h14n h15n
    rw [← baseIdxOf_succ] at f14 f15
    have hx24 : sf.readReg64 .x24 = s.readReg64 .x24 :=
      (SN .x24 (by simp [finG]) (by simp [s1bGprs])).trans (gm .x24 (by simp [keptGprsBs]))
    refine ⟨hc.advance (sf := sf) (arr' := arr')
        (bm' := u64Set bm n (blockBsMask (blockBytes input n))) (mask := r ⟨n % 4, hi⟩) rfl
        hconsts (hspf.trans (hspn.trans hc.sp))
        (((SN .x18 (by simp [finG]) (by simp [s1bGprs])).trans
          (gm .x18 (by simp [keptGprsBs]))).trans hc.x18)
        hc.threshLo hc.threshHi
        ((SN .x21 (by simp [finG]) (by simp [s1bGprs])).trans m21)
        ((SN .x22 (by simp [finG]) (by simp [s1bGprs])).trans m22)
        ((SN .x23 (by simp [finG]) (by simp [s1bGprs])).trans m23)
        ((SN .x16 (by simp [finG]) (by simp [s1bGprs])).trans m16)
        ((gf .x2 (by simp [finG])).trans hx2n) hkeep hemit hbmN,
      f14, f15, ?_, ?_, hx24,
      (gf .x0 (by simp [finG])).trans hx0n, (gf .x1 (by simp [finG])).trans hx1n⟩
    · rw [SN .x26 (by simp [finG]) (by simp [s1bGprs]), m26]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · rw [VN 12#5 (by decide), VN 13#5 (by decide)]
      exact hmid.utf8
  -- the bitmap cell folds back into the bitmap
  have hpost : ∀ (stay' : BitVec 64),
      ((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stay') ∗
        ((stage1LutMem lut ∗ u32Buf out cap arr') ∗ R) =
      LoopMem input lut out bmap extra spv cap bcap (n + 1) arr'
        (u64Set bm n (blockBsMask (blockBytes input n)))
        (ringSet r ⟨n % 4, hi⟩ (stage1BlockStep (blockBytes input n)
          (stage1Blocks input n).2).1) thresh stay' ∗ F := by
    intro stay'
    rw [← hR, ← hG]; unfold LoopMem s1xStack
    rw [← u64Buf_unfocus bmap bcap n bm (blockBsMask (blockBytes input n)) hbcap]
    ac_rfl
  -- 3a. the stay ending
  have stayEnd : (sn.readReg64 .x19).toNat < thresh.toNat → m' = .bs →
      SepWP (stage1WordsProgram base) (donePC base m' s) sn
        ((stage1LutMem lut ∗ u32Buf out cap arr') ∗
          (((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stay) ∗ R))
        (IterPost m' input lut out bmap extra spv x18v n cap bcap F s) := by
    intro hlt hmbs
    subst hmbs
    have ht := bs_flatten_done_stay_spec base sn
      (((spv + 56#64) ↦₆₄ stay) ∗ ((stage1LutMem lut ∗ u32Buf out cap arr') ∗ R)) spv thresh
      hpcn hrunn (hspn.trans hc.sp) halign hlt hc.threshHi
    have htgt : (if (sn.readReg64 .x0).ult (sn.readReg64 .x1) then loopHeadPC base .bs
        else tailCheckPC base .bs) = donePC base .bs s := by
      unfold donePC; rw [hx0n, hx1n]
    rw [htgt] at ht
    refine SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) (SepWP.mono ht ?_)
    rintro sf Pf _ _ ⟨⟨hbump, hspf, hgf, hvf⟩, hentf⟩
    have gf : ∀ q, q ∈ SetupLoopAsm.bsDoneGprs → sf.readReg64 q = sn.readReg64 q := hgf
    have vf : ∀ i, i ∈ idxKeepVregs → sf.readVReg128 i = sn.readVReg128 i := hvf
    obtain ⟨hcore, f14, f15, f26, futf, f24, f0, f1⟩ := fin sf hspf
      (fun q hq => gf q (finG_sub_done q hq)) (fun i hi => vf i (by revert i; decide)) hbump
    refine ⟨arr', _, _, thresh, stay, (hpost stay) ▸ hentf, hcore.toLoopState ?_, f0, f1⟩
    refine ⟨?_, ?_, ?_, f14, f15, f26, ?_, hmid.firstBs, ?_, ?_⟩
    · exact (vf 11#5 (by decide)).trans h11n
    · exact ((vf 29#5 (by decide)).trans ((vn 29#5 (by decide)).trans (vm 29#5 (by decide)))).trans
        hmid.v29
    · exact ((vf 30#5 (by decide)).trans ((vn 30#5 (by decide)).trans (vm 30#5 (by decide)))).trans
        hmid.v30
    · rw [gf .x19 (by simp [SetupLoopAsm.bsDoneGprs])]; exact hlt
    · rw [f24]; exact futf
    · rw [f24]; exact hmid.shape
  have hlo := hc.threshLo
  have hhi := hc.threshHi
  by_cases hclean : hasBackslash (blockBytes input n) = false ∧
      (stage1Blocks input (n + 1)).2.escaped = false
  · rw [if_pos hclean] at hx19n
    have hnot : ¬ (hasBackslash (blockBytes input n) = true ∨
        (stage1Blocks input (n + 1)).2.escaped = true) := by
      rw [hclean.1, hclean.2]; simp
    by_cases hth : thresh.toNat ≤ (s.readReg64 .x19 + 1#64).toNat
    · -- 3b. streak reached the threshold: return to Mode 0
      have hmn : m' = .nobs := by
        rw [← hm']; unfold bsMidNext; rw [if_neg hnot, if_pos hth]
      subst hmn
      have hx19lt : (s.readReg64 .x19).toNat < thresh.toNat := by
        rcases hmid.x19 with h | h
        · rw [h] at hth
          have : ((-1#64 : BitVec 64) + 1#64).toNat = 0 := by decide
          omega
        · exact h
      have hx19add : (s.readReg64 .x19 + 1#64).toNat = (s.readReg64 .x19).toNat + 1 := by
        rw [BitVec.toNat_add]
        have : (1#64 : BitVec 64).toNat = 1 := rfl
        omega
      have hx19ne : s.readReg64 .x19 ≠ 0#64 := by
        intro h0
        rw [h0] at hth
        have : ((0#64 : BitVec 64) + 1#64).toNat = 1 := by decide
        omega
      have hx24s : s.readReg64 .x24 = 0#64 := hmid.x24z hx19lt hx19ne
      have ht := bs_flatten_done_switch_spec base sn
        ((stage1LutMem lut ∗ u32Buf out cap arr') ∗ R) spv thresh stay
        hpcn hrunn (hspn.trans hc.sp) halign (by rw [hx19n]; exact hth)
        (by rw [hx19n, hx19add]; omega)
      have htgt : (if (sn.readReg64 .x0).ult (sn.readReg64 .x1) then loopHeadPC base .nobs
          else tailCheckPC base .nobs) = donePC base .nobs s := by
        unfold donePC; rw [hx0n, hx1n]
      rw [htgt] at ht
      refine SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) (SepWP.mono ht ?_)
      rintro sf Pf _ _ ⟨⟨hbump, f29, f30, f11, f19, hspf, hgf, hvf⟩, hentf⟩
      have gf : ∀ q, q ∈ SetupLoopAsm.bsToMode0Gprs → sf.readReg64 q = sn.readReg64 q := hgf
      have vf : ∀ i, i ∈ SetupLoopAsm.bsToMode0Vregs → sf.readVReg128 i = sn.readVReg128 i := hvf
      obtain ⟨hcore, f14, f15, f26, futf, f24, f0, f1⟩ := fin sf hspf
        (fun q hq => gf q (finG_sub_switch q hq)) (fun i hi => vf i (by revert i; decide)) hbump
      refine ⟨arr', _, _, thresh, sn.readReg64 .x0, (hpost (sn.readReg64 .x0)) ▸ hentf,
        hcore.toLoopState ?_, f0, f1⟩
      refine ⟨f11, f29, f30, f14, f15, f26, f19, hclean.2, f24.trans hx24s, ?_⟩
      rw [← hx24s]; exact futf
    · -- clean block, streak still below the threshold
      refine stayEnd (by rw [hx19n]; omega) ?_
      rw [← hm']; unfold bsMidNext; rw [if_neg hnot, if_neg hth]
  · -- backslash or pending escape: the streak restarts
    rw [if_neg hclean] at hx19n
    have hyes : hasBackslash (blockBytes input n) = true ∨
        (stage1Blocks input (n + 1)).2.escaped = true := by
      cases hb : hasBackslash (blockBytes input n) <;>
        cases he : (stage1Blocks input (n + 1)).2.escaped <;> simp_all
    refine stayEnd (by rw [hx19n]; have : (0#64 : BitVec 64).toNat = 0 := rfl; omega) ?_
    rw [← hm']; unfold bsMidNext; rw [if_pos hyes]

/-! ## A whole Mode 1 iteration -/

/-- **Mode 1 iteration** (`.Lprocess_bs`, raw block bytes in `v0..v3` → loop head / tail check
    of the next mode): nibble split + UTF-8 (whose slow path marks the block "not clean" by
    `x19 := -1`), classification, then `bs_mid_chain_spec`. -/
theorem process_bs_spec (base lut out bmap extra spv x18v thresh stay : BitVec 64)
    (s : State) (F : SepProp)
    (input : ByteArray) (n cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (r : Fin 4 → BitVec 64)
    (hpc : s.pc = base + Stage1Labels.process_bs) (hrun : s.status = .Running)
    (hraw : RawBlockVecs (blockBytes input n) (s.readVReg128 0#5) (s.readVReg128 1#5)
      (s.readVReg128 2#5) (s.readVReg128 3#5))
    (hst : LoopState .bs input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64)
    (hn : n < numBlocks input) (hcap : input.size + 8 ≤ cap) (hbcap : n < bcap) :
    SepWP (stage1WordsProgram base)
      (donePC base (iterNext .bs (blockBytes input n) (stage1Blocks input (n + 1)).2.escaped
        (s.readReg64 .x19) thresh (s.readReg64 .x24)) s) s
      (LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F)
      (IterPost (iterNext .bs (blockBytes input n) (stage1Blocks input (n + 1)).2.escaped
        (s.readReg64 .x19) thresh (s.readReg64 .x24)) input lut out bmap extra spv x18v n cap
        bcap F s) := by
  obtain ⟨hv11, hv29, hv30, hv14, hv15, h26, h19, hfb, hutf, hshape⟩ := hst.mode
  have hc := hst.core
  have hmem : LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay =
      LoopMem input lut out bmap extra spv cap bcap (n + 1) arr bm r thresh stay := by
    unfold LoopMem; rw [firstBsUpTo_succ_of_ne_neg1 input n hfb]
  rw [hmem]
  -- 1. nibble split + UTF-8
  refine SepWP.seq (bs_utf8_step_spec base lut s _ (blocksList input n) (blockBytes input n)
    hpc hrun hraw hc.consts hv11 hutf) ?_
  rintro sa Pa hpca hruna ⟨⟨anib, autf, aconsts, a11, ⟨asp, ag, av⟩, a19⟩, henta⟩
  refine SepWP.weaken_pre henta ?_
  have ga : ∀ q, q ∈ bsUtf8KeptGprs → sa.readReg64 q = s.readReg64 q := ag
  have va : ∀ i, i ∈ bsUtf8KeptVregs → sa.readVReg128 i = s.readVReg128 i := av
  -- 2. classification
  refine SepWP.seq (bs_cls_spec base lut sa _ (blockBytes input n) hpca hruna anib aconsts) ?_
  rintro sb Pb hpcb hrunb ⟨⟨bcls, bconsts, bsp, bg, bv⟩, hentb⟩
  refine SepWP.weaken_pre hentb ?_
  have gb : ∀ q, q ∈ Stage1AAsm.allGprs → sb.readReg64 q = sa.readReg64 q := bg
  have vb : ∀ i, i ∈ upperVregs → sb.readVReg128 i = sa.readVReg128 i := bv
  have G : ∀ q, q ∈ bsUtf8KeptGprs → sb.readReg64 q = s.readReg64 q := fun q hq =>
    (gb q (by
      simp only [bsUtf8KeptGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> simp [Stage1AAsm.allGprs])).trans (ga q hq)
  have V : ∀ i, i ∈ bsUtf8KeptVregs → sb.readVReg128 i = s.readVReg128 i := fun i hi =>
    (vb i (by revert i; decide)).trans (va i hi)
  have hb19 : sb.readReg64 .x19 = sa.readReg64 .x19 := gb .x19 (by simp [Stage1AAsm.allGprs])
  have hb24 : sb.readReg64 .x24 = sa.readReg64 .x24 := gb .x24 (by simp [Stage1AAsm.allGprs])
  -- the streak register and the carry at `.Lbs_3mask`
  have hx19b : sb.readReg64 .x19 =
      bsMidX19 (blockBytes input n) (s.readReg64 .x19) (s.readReg64 .x24) := by
    unfold bsMidX19
    by_cases hC : hasNonAscii (blockBytes input n) = true ∨
        s.readReg64 .x24 &&& 0x8888888888888888#64 ≠ 0#64
    · rw [if_pos hC] at a19 ⊢; rw [hb19]; exact a19.1
    · rw [if_neg hC] at a19 ⊢; rw [hb19]; exact a19.1
  have hmid : BsMid input lut out bmap spv x18v thresh n arr bm r sb := by
    refine
      { core := ⟨bconsts, bsp.trans (asp.trans hc.sp),
          (G .x18 (by simp [bsUtf8KeptGprs])).trans hc.x18, hc.threshLo, hc.threshHi,
          (G .x21 (by simp [bsUtf8KeptGprs])).trans hc.escaped,
          (G .x22 (by simp [bsUtf8KeptGprs])).trans hc.inString,
          (G .x23 (by simp [bsUtf8KeptGprs])).trans hc.prevWasScalar,
          by rw [G .x16 (by simp [bsUtf8KeptGprs])]; exact hc.ring,
          (G .x2 (by simp [bsUtf8KeptGprs])).trans hc.x2, hc.written, hc.bmapWritten⟩
        cls := bcls
        v11 := (vb 11#5 (by decide)).trans a11
        v29 := (V 29#5 (by decide)).trans hv29
        v30 := (V 30#5 (by decide)).trans hv30
        v14 := (V 14#5 (by decide)).trans hv14
        v15 := (V 15#5 (by decide)).trans hv15
        x26 := (G .x26 (by simp [bsUtf8KeptGprs])).trans h26
        x19 := ?_
        x24z := ?_
        shape := ?_
        firstBs := by rw [firstBsUpTo_succ_of_ne_neg1 input n hfb]; exact hfb
        utf8 := ?_ }
    · by_cases hC : hasNonAscii (blockBytes input n) = true ∨
          s.readReg64 .x24 &&& 0x8888888888888888#64 ≠ 0#64
      · rw [if_pos hC] at a19; exact Or.inl (hb19.trans a19.1)
      · rw [if_neg hC] at a19; right; rw [hb19, a19.1]; exact h19
    · intro hlt hne
      by_cases hC : hasNonAscii (blockBytes input n) = true ∨
          s.readReg64 .x24 &&& 0x8888888888888888#64 ≠ 0#64
      · rw [if_pos hC] at a19
        rw [hb19, a19.1] at hlt
        have h1 : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
        have := hc.threshHi
        omega
      · rw [if_neg hC] at a19
        rw [hb24, a19.2]
        have hz : ¬ s.readReg64 .x24 &&& 0x8888888888888888#64 ≠ 0#64 := fun h => hC (Or.inr h)
        rw [hshape.test_iff] at hz
        exact Classical.not_not.mp hz
    · by_cases hC : hasNonAscii (blockBytes input n) = true ∨
          s.readReg64 .x24 &&& 0x8888888888888888#64 ≠ 0#64
      · rw [if_pos hC] at a19; rw [hb24]; exact a19.2
      · rw [if_neg hC] at a19; rw [hb24, a19.2]; exact hshape
    · rw [vb 12#5 (by decide), vb 13#5 (by decide), hb24, blocksList_succ]
      exact autf
  have hx0 := G .x0 (by simp [bsUtf8KeptGprs])
  have hx1 := G .x1 (by simp [bsUtf8KeptGprs])
  have h := bs_mid_chain_spec base lut out bmap extra spv x18v thresh stay sb F input n cap bcap
    arr bm r hpcb hrunb hmid halign hn hcap hbcap
  rw [hx19b] at h
  have hdone : ∀ m', donePC base m' sb = donePC base m' s := by
    intro m'; unfold donePC; rw [hx0, hx1]
  rw [hdone] at h
  refine SepWP.mono h ?_
  rintro sf Pf _ _ ⟨arr', bm', r', thresh', stay', hent, hls, hf0, hf1⟩
  exact ⟨arr', bm', r', thresh', stay', hent, hls, hf0.trans hx0, hf1.trans hx1⟩

end SimdJson.Proofs.ChainBs
