import SimdJson.Proofs.Stage1Mid
import SimdJson.Proofs.IterDefs
import SimdJson.Proofs.Stage1Bridge
import SimdJson.Proofs.Stage1Bytes
import SimdJson.Proofs.Stage1AAsm
import SimdJson.Proofs.Utf8Asm
import SimdJson.Proofs.SetupLoopAsm
import SimdJson.Proofs.TailCopyAsm
import SimdJson.Proofs.ChainNobs
import SimdJson.Proofs.ChainUtf8
import SimdJson.Proofs.ChainBs

/-!
# One Main-Loop Iteration of `_simdjson_stage1_lut` (all three modes)

* `utf8_entry_chain_spec`: the Mode 2 body from `.Lutf8_nobs_do_utf8` (`Utf8Entry`) to the loop
  head / tail check of Mode 1 (backslash), or of Mode 2 / Mode 0 (no backslash; Mode 0 once the
  streak of pure-ASCII blocks reaches the threshold).
* `process_spec`: from `processPC base m` (raw block in `v0..v3`, `LoopState m`) to the loop head /
  tail check of `iterNext m …`, the mode the machine state at the start of the iteration
  determines.
* `full_iter_spec : FullIterSpec`: block load from the loop head, then `process_spec`.
* `tail_iter_spec : TailIterSpec`: space-padded tail copy from the tail check, then `process_spec`.
-/

namespace SimdJson.Proofs.IterAsm

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Utf8State SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Final
open SimdJson.Proofs.Stage1Prog SimdJson.Proofs.Stage1Mid SimdJson.Proofs.Stage1Bridge
open SimdJson.Proofs.IterDefs
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf)
open SimdJson.Proofs.TailCopyAsm (bytesAt padBlock blockChunk padBlock_length
  rawBlockVecs_of_chunks tail_check_tail_spec loopState_of_tailFrame TailFrame tailKeptGprs)
open SimdJson.Proofs.SetupLoopAsm (load_block_chunks_spec LoadFrame loadGprs loadVregs)
open SimdJson.Proofs.Stage1AAsm (nobs_cls_dispatch_spec dispKeptGprsNo19 dispKeptVregs modeVregs
  nextThresh nextThresh_bounds minU)
open SimdJson.Proofs.Utf8Asm (utf8_nobs_utf8_cls_spec process_utf8_nobs_nibbles_spec
  enter_utf8_nobs_spec utf8NobsKeptGprs allLiveGprs nibblesKeptVregs enterUtf8KeptGprs
  enterUtf8KeptVregs utf8NobsKeptVregs)
open SimdJson.Proofs.ChainNobs (nobs_mid_chain_spec)
open SimdJson.Proofs.ChainUtf8 (utf8_mid_chain_spec)
open SimdJson.Proofs.ChainBs (bs_mid_chain_spec process_bs_spec)

/-! ## Glue -/

/-- GPRs read by `CoreState`. -/
private def coreGprs : List Reg := [.x2, .x16, .x18, .x21, .x22, .x23]

/-- `CoreState` transfers to a state that agrees on the constants, `sp` and `coreGprs`; the
    threshold may change (within its bounds) and so may bitmap words at or above `n`. -/
private theorem core_transfer {input : ByteArray} {lut out bmap spv x18v thresh thresh' : BitVec 64}
    {n : Nat} {arr : Nat → BitVec 32} {bm bm' : Nat → BitVec 64} {r : Fin 4 → BitVec 64}
    {s sf : State}
    (h : CoreState input lut out bmap spv x18v thresh n arr bm r s) (hc : CommonConsts lut sf)
    (hsp : sf.sp = s.sp) (g : ∀ q, q ∈ coreGprs → sf.readReg64 q = s.readReg64 q)
    (hlo : 2 ≤ thresh'.toNat) (hhi : thresh'.toNat ≤ 64)
    (hbm : ∀ b, b < n → bm' b = bm b) :
    CoreState input lut out bmap spv x18v thresh' n arr bm' r sf :=
  ⟨hc, hsp.trans h.sp, (g .x18 (by simp [coreGprs])).trans h.x18, hlo, hhi,
    (g .x21 (by simp [coreGprs])).trans h.escaped,
    (g .x22 (by simp [coreGprs])).trans h.inString,
    (g .x23 (by simp [coreGprs])).trans h.prevWasScalar,
    by rw [g .x16 (by simp [coreGprs])]; exact h.ring,
    (g .x2 (by simp [coreGprs])).trans h.x2, h.written,
    fun b hb => (hbm b hb).trans (h.bmapWritten b hb)⟩

/-- `coreGprs ⊆ L` for the concrete frame lists of the blocks composed here. -/
local macro "csub" : tactic =>
  `(tactic| (
    intro q hq
    simp only [coreGprs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h | h | h <;> subst h <;>
      simp [utf8NobsKeptGprs, allLiveGprs, dispKeptGprsNo19, enterUtf8KeptGprs]))

/-- Re-base `donePC` / `IterPost` from a mid-iteration state `sb` to the entry state `s` when
    `x0`, `x1` agree. -/
private theorem iter_shift {prog : Program} {base : BitVec 64} {m' : Mode} {input : ByteArray}
    {lut out bmap extra spv x18v : BitVec 64} {n cap bcap : Nat} {F P : SepProp} {s sb : State}
    (h0 : sb.readReg64 .x0 = s.readReg64 .x0) (h1 : sb.readReg64 .x1 = s.readReg64 .x1)
    (h : SepWP prog (donePC base m' sb) sb P
      (IterPost m' input lut out bmap extra spv x18v n cap bcap F sb)) :
    SepWP prog (donePC base m' s) sb P
      (IterPost m' input lut out bmap extra spv x18v n cap bcap F s) := by
  have hdone : donePC base m' sb = donePC base m' s := by unfold donePC; rw [h0, h1]
  rw [hdone] at h
  refine SepWP.mono h ?_
  rintro sf Pf _ _ ⟨arr', bm', r', thresh', stay', hent, hls, hf0, hf1⟩
  exact ⟨arr', bm', r', thresh', stay', hent, hls, hf0.trans h0, hf1.trans h1⟩

private theorem u64Set_self (bm : Nat → BitVec 64) (n : Nat) : u64Set bm n (bm n) = bm := by
  funext i
  unfold u64Set
  split
  · next h => rw [h]
  · rfl

/-- The high nibble of an ASCII byte is below every "incomplete sequence" threshold. -/
private theorem hiNib_ascii (b : UInt8) (h : b ≤ 0x7f) :
    b.toBitVec >>> 4 < 15#8 ∧ b.toBitVec >>> 4 < 14#8 ∧ b.toBitVec >>> 4 < 12#8 := by
  have h' : b.toBitVec ≤ 0x7f#8 := h
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-! ## 1. The Mode 2 body from `.Lutf8_nobs_do_utf8` -/

theorem utf8_entry_chain_spec (base lut out bmap extra spv x18v thresh stay : BitVec 64)
    (s : State) (F : SepProp)
    (input : ByteArray) (n cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (r : Fin 4 → BitVec 64)
    (hpc : s.pc = base + Stage1Labels.utf8_nobs_do_utf8) (hrun : s.status = .Running)
    (hent : Utf8Entry input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64)
    (hn : n < numBlocks input) (hcap : input.size + 8 ≤ cap) (hbcap : n < bcap)
    (hn31 : 64 * n < 2 ^ 31) :
    SepWP (stage1WordsProgram base)
      (donePC base (if hasBackslash (blockBytes input n) then Mode.bs
        else utf8MidNext (utf8MidX19 (blockBytes input n) (s.readReg64 .x19)) thresh) s) s
      (LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F)
      (IterPost (if hasBackslash (blockBytes input n) then Mode.bs
        else utf8MidNext (utf8MidX19 (blockBytes input n) (s.readReg64 .x19)) thresh)
        input lut out bmap extra spv x18v n cap bcap F s) := by
  have hc := hent.core
  have hx26t : (s.readReg64 .x26).truncate 32 = baseIdxOf n := by
    rw [hent.x26]; exact mode2_x26_truncate_eq n
  have hcell : bmap + (s.readReg64 .x26).sshiftRight 3 + 32#64 =
      bmap + BitVec.ofNat 64 (8 * n) := by
    rw [hent.x26]; exact mode2_x26_asr3_add32 bmap n (by omega)
  have hoff : ((s.readReg64 .x26).truncate 32 + 256#32).zeroExtend 64 =
      BitVec.ofNat 64 (64 * n) := by
    rw [hx26t]; exact baseIdxOf_add256_zeroExtend n hn31
  generalize hG : (ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
    u64BufRest bmap bcap n bm ∗ (extra ↦₆₄ bmap) ∗ ((spv + 48#64) ↦₆₄ thresh) ∗
    ((spv + 56#64) ↦₆₄ stay) ∗ ((spv + 296#64) ↦₆₄ out) ∗ F) = G
  have hmem : ∀ (nb : Nat) (v : BitVec 64),
      ((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗
        ((extra + 8#64) ↦₆₄ firstBsUpTo input nb) ∗
        ((bmap + BitVec.ofNat 64 (8 * n)) ↦₆₄ v) ∗ G =
      LoopMem input lut out bmap extra spv cap bcap nb arr (u64Set bm n v) r thresh stay ∗ F := by
    intro nb v
    rw [← hG]; unfold LoopMem extraMem s1xStack
    rw [← u64Buf_unfocus bmap bcap n bm v hbcap]
    ac_rfl
  have hpre : LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F =
      ((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗
        ((extra + 8#64) ↦₆₄ firstBsUpTo input n) ∗
        ((bmap + BitVec.ofNat 64 (8 * n)) ↦₆₄ bm n) ∗ G := by
    rw [hmem n (bm n), u64Set_self]
  rw [hpre]
  have h1 := utf8_nobs_utf8_cls_spec base lut s G (blocksList input n) (blockBytes input n)
    (baseIdxOf n) spv bmap extra (firstBsUpTo input n) (bmap + BitVec.ofNat 64 (8 * n)) (bm n)
    hpc hrun hc.sp halign hcell hent.nib hc.consts hent.v11 hx26t hent.utf8
  cases hb : hasBackslash (blockBytes input n)
  · -- no backslash: Mode 2 two-mask path
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    refine SepWP.seq h1 ?_
    rintro sb Pb hpcb hrunb ⟨⟨bcls, bconsts, bsp, bg, butf, b24, bv, b26, b19, b13⟩, hentb⟩
    refine SepWP.weaken_pre (Entails.trans hentb (Entails.of_eq (hmem n 0#64))) ?_
    have G' : ∀ q, q ∈ utf8NobsKeptGprs → sb.readReg64 q = s.readReg64 q := bg
    have V : ∀ i, i ∈ utf8NobsKeptVregs → sb.readVReg128 i = s.readVReg128 i := bv
    have hx19 : sb.readReg64 .x19 = utf8MidX19 (blockBytes input n) (s.readReg64 .x19) := b19
    have hlt := hent.x19
    have hhi := hc.threshHi
    have hmid : Utf8Mid input lut out bmap spv x18v thresh n arr (u64Set bm n 0#64) r sb := by
      refine
        { core := core_transfer hc bconsts bsp (fun q hq => G' q (by revert q hq; csub))
            hc.threshLo hc.threshHi (fun b hb' => by
              unfold u64Set; rw [if_neg (by omega)])
          cls := bcls
          nobs := hb
          esc := hent.esc
          v11 := (V 11#5 (by decide)).trans hent.v11
          v29 := (V 29#5 (by decide)).trans hent.v29
          x26 := b26.trans hent.x26
          x19 := ?_
          v13 := ?_
          bmN := ?_
          utf8 := by rw [blocksList_succ]; exact butf }
      · rw [b19]
        split
        · have : (0#64 : BitVec 64).toNat = 0 := rfl
          omega
        · rw [BitVec.toNat_add]
          have : (1#64 : BitVec 64).toNat = 1 := rfl
          omega
      · intro hth
        rw [b19] at hth
        cases ha : hasNonAscii (blockBytes input n)
        · have hasc := (hasNonAscii_eq_false_iff _).mp ha
          rw [← lane8_eq_laneN (sb.readVReg128 13#5) ⟨13, by omega⟩,
            ← lane8_eq_laneN (sb.readVReg128 13#5) ⟨14, by omega⟩,
            ← lane8_eq_laneN (sb.readVReg128 13#5) ⟨15, by omega⟩, b13, b13, b13]
          exact ⟨(hiNib_ascii _ (hasc _)).1, (hiNib_ascii _ (hasc _)).2.1,
            (hiNib_ascii _ (hasc _)).2.2⟩
        · rw [ha] at hth
          simp only [↓reduceIte] at hth
          have : (0#64 : BitVec 64).toNat = 0 := rfl
          have := hc.threshLo
          omega
      · unfold u64Set; rw [if_pos rfl]
        exact ((Stage1AAsm.blockBsMask_eq_zero_iff _).mpr hb).symm
    have h2 := utf8_mid_chain_spec base lut out bmap extra spv x18v thresh stay sb F input n cap
      bcap arr (u64Set bm n 0#64) r hpcb hrunb hmid halign hn hcap (by omega)
    rw [hx19] at h2
    exact iter_shift (G' .x0 (by simp [utf8NobsKeptGprs])) (G' .x1 (by simp [utf8NobsKeptGprs])) h2
  · -- backslash: switch to Mode 1
    simp only [hb, ↓reduceIte] at h1 ⊢
    refine SepWP.seq h1 ?_
    rintro sb Pb hpcb hrunb
      ⟨⟨bcls, bconsts, bsp, bg, butf, b11, b29, b30, b14, b15, b26, b19, bshape⟩, hentb⟩
    rw [hoff, firstBsUpTo_min_of_bs input n hb hn31] at hentb
    have hmem' := hmem (n + 1) (bm n)
    rw [u64Set_self] at hmem'
    refine SepWP.weaken_pre (Entails.trans hentb (Entails.of_eq hmem')) ?_
    have G' : ∀ q, q ∈ utf8NobsKeptGprs → sb.readReg64 q = s.readReg64 q := bg
    have hmid : BsMid input lut out bmap spv x18v thresh n arr bm r sb := by
      refine
        { core := core_transfer hc bconsts bsp (fun q hq => G' q (by revert q hq; csub))
            hc.threshLo hc.threshHi (fun _ _ => rfl)
          cls := bcls
          v11 := b11
          v29 := b29
          v30 := b30
          v14 := b14
          v15 := b15
          x26 := by rw [b26, hoff, ofNat64_64mul_lsr3 n hn31]
          x19 := by
            right; rw [b19]
            have : (0#64 : BitVec 64).toNat = 0 := rfl
            have := hc.threshLo
            omega
          x24z := fun _ hne => absurd b19 hne
          shape := bshape
          firstBs := firstBsUpTo_succ_ne_neg1_of_bs input n hb hn31
          utf8 := by rw [blocksList_succ]; exact butf }
    have h2 := bs_mid_chain_spec base lut out bmap extra spv x18v thresh stay sb F input n cap bcap
      arr bm r hpcb hrunb hmid halign hn hcap hbcap
    rw [bsMidNext_of_bs _ _ _ _ hb] at h2
    exact iter_shift (G' .x0 (by simp [utf8NobsKeptGprs])) (G' .x1 (by simp [utf8NobsKeptGprs])) h2

/-! ## 2. The body of an iteration, any mode -/

private theorem process_utf8 (base lut out bmap extra spv x18v thresh stay : BitVec 64)
    (s : State) (F : SepProp)
    (input : ByteArray) (n cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (r : Fin 4 → BitVec 64)
    (hpc : s.pc = processPC base .utf8) (hrun : s.status = .Running)
    (hraw : RawBlockVecs (blockBytes input n) (s.readVReg128 0#5) (s.readVReg128 1#5)
      (s.readVReg128 2#5) (s.readVReg128 3#5))
    (hst : LoopState .utf8 input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64)
    (hn : n < numBlocks input) (hcap : input.size + 8 ≤ cap) (hbcap : n < bcap)
    (hn31 : 64 * n < 2 ^ 31) :
    SepWP (stage1WordsProgram base)
      (donePC base (iterNext .utf8 (blockBytes input n) (stage1Blocks input (n + 1)).2.escaped
        (s.readReg64 .x19) thresh (s.readReg64 .x24)) s) s
      (LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F)
      (IterPost (iterNext .utf8 (blockBytes input n) (stage1Blocks input (n + 1)).2.escaped
        (s.readReg64 .x19) thresh (s.readReg64 .x24)) input lut out bmap extra spv x18v n cap
        bcap F s) := by
  obtain ⟨h11, h29, h26, h19, hesc, hu⟩ := hst.mode
  have hc := hst.core
  refine SepWP.seq (process_utf8_nobs_nibbles_spec base lut s _ (blockBytes input n) hpc hrun
    hraw hc.consts) ?_
  rintro sa Pa hpca hruna ⟨⟨anib, aconsts, asp, ag, av⟩, henta⟩
  refine SepWP.weaken_pre henta ?_
  have G : ∀ q, q ∈ allLiveGprs → sa.readReg64 q = s.readReg64 q := ag
  have V : ∀ i, i ∈ nibblesKeptVregs → sa.readVReg128 i = s.readVReg128 i := av
  have hent : Utf8Entry input lut out bmap spv x18v thresh n arr bm r sa := by
    refine ⟨core_transfer hc aconsts asp (fun q hq => G q (by revert q hq; csub)) hc.threshLo
        hc.threshHi (fun _ _ => rfl), anib, hesc,
      (V 11#5 (by decide)).trans h11, (V 29#5 (by decide)).trans h29,
      (G .x26 (by simp [allLiveGprs])).trans h26, ?_, ?_⟩
    · rw [G .x19 (by simp [allLiveGprs])]; exact h19
    · rw [V 12#5 (by decide), V 13#5 (by decide), V 30#5 (by decide)]; exact hu
  have h2 := utf8_entry_chain_spec base lut out bmap extra spv x18v thresh stay sa F input n cap
    bcap arr bm r hpca hruna hent halign hn hcap hbcap hn31
  rw [G .x19 (by simp [allLiveGprs])] at h2
  exact iter_shift (G .x0 (by simp [allLiveGprs])) (G .x1 (by simp [allLiveGprs])) h2

private theorem process_nobs (base lut out bmap extra spv x18v thresh stay : BitVec 64)
    (s : State) (F : SepProp)
    (input : ByteArray) (n cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (r : Fin 4 → BitVec 64)
    (hpc : s.pc = processPC base .nobs) (hrun : s.status = .Running)
    (hraw : RawBlockVecs (blockBytes input n) (s.readVReg128 0#5) (s.readVReg128 1#5)
      (s.readVReg128 2#5) (s.readVReg128 3#5))
    (hst : LoopState .nobs input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64)
    (hn : n < numBlocks input) (hcap : input.size + 8 ≤ cap) (hbcap : n < bcap)
    (hn31 : 64 * n < 2 ^ 31) :
    SepWP (stage1WordsProgram base) (donePC base (nextMode .nobs (blockBytes input n)) s) s
      (LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F)
      (IterPost (nextMode .nobs (blockBytes input n)) input lut out bmap extra spv x18v n cap
        bcap F s) := by
  obtain ⟨h11, h29, h30, h14, h15, h26, h19, hesc, h24, hu⟩ := hst.mode
  have hc := hst.core
  generalize hG : (ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ u64Buf bmap bcap bm ∗
    (extra ↦₆₄ bmap) ∗ ((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 296#64) ↦₆₄ out) ∗ F) = G
  have hmem : ∀ (th : BitVec 64) (nb : Nat),
      ((spv + 40#64) ↦₆₄ extra) ∗ ((spv + 48#64) ↦₆₄ th) ∗ ((spv + 56#64) ↦₆₄ stay) ∗
        ((extra + 8#64) ↦₆₄ firstBsUpTo input nb) ∗ G =
      LoopMem input lut out bmap extra spv cap bcap nb arr bm r th stay ∗ F := by
    intro th nb
    rw [← hG]; unfold LoopMem extraMem s1xStack
    ac_rfl
  rw [← hmem thresh n]
  have h1 := nobs_cls_dispatch_spec base lut s G (blockBytes input n) spv extra thresh stay
    (firstBsUpTo input n) hpc hrun hraw hc.consts h24 hc.sp halign
  have hthb := nextThresh_bounds (stayStart := stay) (curX0 := s.readReg64 .x0) hc.threshLo
    hc.threshHi
  cases ha : hasNonAscii (blockBytes input n)
  · cases hb : hasBackslash (blockBytes input n)
    · -- ASCII, no backslash: stay in Mode 0
      have hm : nextMode .nobs (blockBytes input n) = .nobs := by simp [nextMode, ha, hb]
      rw [hm]
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Bool.or_self, Bool.not_false,
        Bool.and_false] at h1
      refine SepWP.seq h1 ?_
      rintro sd Pd hpcd hrund ⟨⟨dconsts, dsp, dg, dv, d19, dcls, _, dmode⟩, hentd⟩
      refine SepWP.weaken_pre (Entails.trans hentd (Entails.of_eq (hmem thresh n))) ?_
      have G' : ∀ q, q ∈ dispKeptGprsNo19 → sd.readReg64 q = s.readReg64 q := dg
      have V : ∀ i, i ∈ dispKeptVregs → sd.readVReg128 i = s.readVReg128 i := dv
      have M : ∀ i, i ∈ modeVregs → sd.readVReg128 i = s.readVReg128 i := dmode
      have hmid : NobsMid input lut out bmap spv x18v thresh n arr bm r sd :=
        ⟨core_transfer hc dconsts dsp (fun q hq => G' q (by revert q hq; csub)) hc.threshLo
            hc.threshHi (fun _ _ => rfl),
          ⟨(M 11#5 (by decide)).trans h11, (M 29#5 (by decide)).trans h29,
            (M 30#5 (by decide)).trans h30, (V 14#5 (by decide)).trans h14,
            (V 15#5 (by decide)).trans h15, (G' .x26 (by simp [dispKeptGprsNo19])).trans h26,
            d19.trans h19, hesc, (G' .x24 (by simp [dispKeptGprsNo19])).trans h24,
            by rw [V 12#5 (by decide), V 13#5 (by decide)]; exact hu⟩,
          dcls, ha, hb⟩
      exact iter_shift (G' .x0 (by simp [dispKeptGprsNo19])) (G' .x1 (by simp [dispKeptGprsNo19]))
        (nobs_mid_chain_spec base lut out bmap extra spv x18v thresh stay sd F input n cap bcap
          arr bm r hpcd hrund hmid halign hn hcap hbcap)
    · -- ASCII with backslash: switch to Mode 1
      have hm : nextMode .nobs (blockBytes input n) = .bs := by simp [nextMode, ha, hb]
      rw [hm]
      simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.not_false,
        Bool.and_self, Bool.and_true] at h1
      refine SepWP.seq h1 ?_
      rintro sd Pd hpcd hrund ⟨⟨dconsts, dsp, dg, dv, d19, dcls, d29, d30, d11⟩, hentd⟩
      have hbs' : minU (firstBsUpTo input n)
          ((lane32 (s.readVReg128 14#5) 0 + 256#32).zeroExtend 64) =
          firstBsUpTo input (n + 1) := by
        rw [h14, lane32_splat32, baseIdxOf_add256_zeroExtend n hn31]
        unfold minU
        exact firstBsUpTo_min_of_bs input n hb hn31
      rw [hbs'] at hentd
      refine SepWP.weaken_pre (Entails.trans hentd (Entails.of_eq (hmem _ (n + 1)))) ?_
      have G' : ∀ q, q ∈ dispKeptGprsNo19 → sd.readReg64 q = s.readReg64 q := dg
      have V : ∀ i, i ∈ dispKeptVregs → sd.readVReg128 i = s.readVReg128 i := dv
      have hx24d : sd.readReg64 .x24 = 0#64 := (G' .x24 (by simp [dispKeptGprsNo19])).trans h24
      have hmid : BsMid input lut out bmap spv x18v
          (nextThresh thresh stay (s.readReg64 .x0)) n arr bm r sd := by
        refine
          { core := core_transfer hc dconsts dsp (fun q hq => G' q (by revert q hq; csub))
              hthb.1 hthb.2 (fun _ _ => rfl)
            cls := dcls
            v11 := d11
            v29 := d29
            v30 := d30
            v14 := (V 14#5 (by decide)).trans h14
            v15 := (V 15#5 (by decide)).trans h15
            x26 := (G' .x26 (by simp [dispKeptGprsNo19])).trans h26
            x19 := by
              right; rw [d19]
              have : (0#64 : BitVec 64).toNat = 0 := rfl
              have := hthb.1
              omega
            x24z := fun _ _ => hx24d
            shape := by rw [hx24d]; exact X24Shape.zero
            firstBs := firstBsUpTo_succ_ne_neg1_of_bs input n hb hn31
            utf8 := ?_ }
        rw [V 12#5 (by decide), V 13#5 (by decide), hx24d, blocksList_succ]
        exact utf8Inv_fast _ hu ((hasNonAscii_eq_false_iff _).mp ha) (by decide)
      have h2 := bs_mid_chain_spec base lut out bmap extra spv x18v
        (nextThresh thresh stay (s.readReg64 .x0)) stay sd F input n cap bcap arr bm r hpcd hrund
        hmid halign hn hcap hbcap
      rw [bsMidNext_of_bs _ _ _ _ hb] at h2
      exact iter_shift (G' .x0 (by simp [dispKeptGprsNo19])) (G' .x1 (by simp [dispKeptGprsNo19]))
        h2
  · -- non-ASCII: enter Mode 2 (and possibly on to Mode 1)
    have hm : nextMode .nobs (blockBytes input n) =
        (if hasBackslash (blockBytes input n) then Mode.bs else Mode.utf8) := by
      simp [nextMode, ha]
    rw [hm]
    simp only [ha, ↓reduceIte, Bool.true_or, Bool.not_true, Bool.false_and,
      Bool.false_eq_true] at h1
    refine SepWP.seq h1 ?_
    rintro sd Pd hpcd hrund ⟨⟨dconsts, dsp, dg, dv, d19, dnib, dmode⟩, hentd⟩
    refine SepWP.weaken_pre (Entails.trans hentd (Entails.of_eq (hmem _ n))) ?_
    have G' : ∀ q, q ∈ dispKeptGprsNo19 → sd.readReg64 q = s.readReg64 q := dg
    have V : ∀ i, i ∈ dispKeptVregs → sd.readVReg128 i = s.readVReg128 i := dv
    have M : ∀ i, i ∈ modeVregs → sd.readVReg128 i = s.readVReg128 i := dmode
    refine SepWP.seq (enter_utf8_nobs_spec base lut sd _ (blocksList input n) (baseIdxOf n)
      hpcd hrund dconsts ((V 14#5 (by decide)).trans h14)
      ((G' .x24 (by simp [dispKeptGprsNo19])).trans h24)
      (by rw [V 12#5 (by decide), V 13#5 (by decide)]; exact hu)) ?_
    rintro se Pe hpce hrune ⟨⟨_, e26, eutf, econsts, esp, eg, ev⟩, hente⟩
    refine SepWP.weaken_pre hente ?_
    have GE : ∀ q, q ∈ enterUtf8KeptGprs → se.readReg64 q = sd.readReg64 q := eg
    have VE : ∀ i, i ∈ enterUtf8KeptVregs → se.readVReg128 i = sd.readVReg128 i := ev
    have hx19e : se.readReg64 .x19 = 0#64 :=
      ((GE .x19 (by simp [enterUtf8KeptGprs])).trans d19).trans h19
    have hent : Utf8Entry input lut out bmap spv x18v (nextThresh thresh stay (s.readReg64 .x0))
        n arr bm r se := by
      refine ⟨core_transfer hc econsts (esp.trans dsp)
          (fun q hq => (GE q (by revert q hq; csub)).trans (G' q (by revert q hq; csub)))
          hthb.1 hthb.2 (fun _ _ => rfl),
        ?_, hesc, (VE 11#5 (by decide)).trans ((M 11#5 (by decide)).trans h11),
        (VE 29#5 (by decide)).trans ((M 29#5 (by decide)).trans h29),
        e26.trans (baseIdxOf_signExtend_eq n hn31), ?_, eutf⟩
      · rw [VE 0#5 (by decide), VE 1#5 (by decide), VE 2#5 (by decide), VE 3#5 (by decide),
          VE 4#5 (by decide), VE 5#5 (by decide), VE 6#5 (by decide), VE 7#5 (by decide)]
        exact dnib
      · rw [hx19e]
        have : (0#64 : BitVec 64).toNat = 0 := rfl
        have := hthb.1
        omega
    have hx0 : se.readReg64 .x0 = s.readReg64 .x0 :=
      (GE .x0 (by simp [enterUtf8KeptGprs])).trans (G' .x0 (by simp [dispKeptGprsNo19]))
    have hx1 : se.readReg64 .x1 = s.readReg64 .x1 :=
      (GE .x1 (by simp [enterUtf8KeptGprs])).trans (G' .x1 (by simp [dispKeptGprsNo19]))
    have h2 := utf8_entry_chain_spec base lut out bmap extra spv x18v
      (nextThresh thresh stay (s.readReg64 .x0)) stay se F input n cap bcap arr bm r hpce hrune
      hent halign hn hcap hbcap hn31
    have hmn : utf8MidNext (utf8MidX19 (blockBytes input n) (se.readReg64 .x19))
        (nextThresh thresh stay (s.readReg64 .x0)) = .utf8 := by
      unfold utf8MidX19; rw [ha]
      exact utf8MidNext_zero _ hthb.1
    rw [hmn] at h2
    exact iter_shift hx0 hx1 h2

theorem process_spec (m : Mode) (base lut out bmap extra spv x18v thresh stay : BitVec 64)
    (s : State) (F : SepProp)
    (input : ByteArray) (n cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (r : Fin 4 → BitVec 64)
    (hpc : s.pc = processPC base m) (hrun : s.status = .Running)
    (hraw : RawBlockVecs (blockBytes input n) (s.readVReg128 0#5) (s.readVReg128 1#5)
      (s.readVReg128 2#5) (s.readVReg128 3#5))
    (hst : LoopState m input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64)
    (hn : n < numBlocks input) (hcap : input.size + 8 ≤ cap) (hbcap : n < bcap)
    (hn31 : 64 * n < 2 ^ 31) :
    SepWP (stage1WordsProgram base) (donePC base (nextModeAt m input n thresh s) s) s
      (LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗ F)
      (IterPost (nextModeAt m input n thresh s) input lut out bmap extra spv x18v n cap bcap
        F s) := by
  unfold nextModeAt
  cases m with
  | nobs =>
    exact process_nobs base lut out bmap extra spv x18v thresh stay s F input n cap bcap arr bm r
      hpc hrun hraw hst halign hn hcap hbcap hn31
  | utf8 =>
    exact process_utf8 base lut out bmap extra spv x18v thresh stay s F input n cap bcap arr bm r
      hpc hrun hraw hst halign hn hcap hbcap hn31
  | bs =>
    exact process_bs_spec base lut out bmap extra spv x18v thresh stay s F input n cap bcap arr bm
      r hpc hrun hraw hst halign hn hcap hbcap

/-! ## 3. A full block from the loop head -/

/-- Carve the `m` bytes at offset `k` out of a byte array (and put them back). -/
theorem bytesAt_split (buf : BitVec 64) (l : List (BitVec 8)) (k m : Nat)
    (h : k + m ≤ l.length) :
    bytesAt buf l =
      (bytesAt (buf + BitVec.ofNat 64 k) ((l.drop k).take m) ∗
        (bytesAt buf (l.take k) ∗ bytesAt (buf + BitVec.ofNat 64 (k + m)) (l.drop (k + m)))) := by
  have e : l = l.take k ++ ((l.drop k).take m ++ l.drop (k + m)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hk : (l.take k).length = k := List.length_take_of_le (by omega)
  have hm : ((l.drop k).take m).length = m :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  conv => lhs; rw [e]
  unfold bytesAt
  rw [pointsToBytes_append, hk, pointsToBytes_append_off buf k (k + m) _ _ (by rw [hm])]
  ac_rfl

private theorem tailFrame_of_loadFrame {s sf : State} (h : LoadFrame s sf) : TailFrame s sf :=
  ⟨h.1, fun q hq => h.2.2.1 q (by revert q hq; simp [tailKeptGprs, loadGprs]),
    fun i hi => h.2.2.2 i (by revert i hi; decide)⟩

theorem full_iter_spec : FullIterSpec := by
  intro m base lut out bmap extra spv x18v buf thresh stay s F input n cap bcap arr bm r hpc hrun
    hx0 hfull hst halign hcap hbcap hsize
  have hlen := fullBlock_length input n hfull
  have hsplit := bytesAt_split buf (inputBytes input) (64 * n) 64
    (by rw [inputBytes_length]; omega)
  generalize (bytesAt buf ((inputBytes input).take (64 * n)) ∗
    bytesAt (buf + BitVec.ofNat 64 (64 * n + 64)) ((inputBytes input).drop (64 * n + 64))) = Q
    at hsplit
  change bytesAt buf (inputBytes input) =
    (bytesAt (buf + BitVec.ofNat 64 (64 * n)) (fullBlock input n) ∗ Q) at hsplit
  generalize hL : LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay = L
  have hpre : (bytesAt buf (inputBytes input) ∗ L ∗ F) =
      (bytesAt (buf + BitVec.ofNat 64 (64 * n)) (fullBlock input n) ∗ (Q ∗ L ∗ F)) := by
    rw [hsplit]; ac_rfl
  rw [hpre]
  refine SepWP.seq (load_block_chunks_spec base m s _ _ (fullBlock input n) hlen hpc hrun hx0) ?_
  rintro sm Pm hpcm hrunm ⟨⟨m0, c0, c1, c2, c3, hfr⟩, hent⟩
  have hraw := rawBlockVecs_of_chunks hlen (fun j hj => fullBlock_getElem input n hfull j hj)
    c0 c1 c2 c3
  have hstm := loopState_of_tailFrame hst (tailFrame_of_loadFrame hfr)
  have e1 : sm.readReg64 .x1 = s.readReg64 .x1 := hfr.2.2.1 .x1 (by simp [loadGprs])
  have e19 : sm.readReg64 .x19 = s.readReg64 .x19 := hfr.2.2.1 .x19 (by simp [loadGprs])
  have e24 : sm.readReg64 .x24 = s.readReg64 .x24 := hfr.2.2.1 .x24 (by simp [loadGprs])
  have ex0 : sm.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * (n + 1)) := by
    rw [m0, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
  have hnb : n < numBlocks input := by unfold numBlocks; omega
  have hA := process_spec m base lut out bmap extra spv x18v thresh stay sm
    (F ∗ bytesAt (buf + BitVec.ofNat 64 (64 * n)) (fullBlock input n) ∗ Q) input n cap bcap arr
    bm r hpcm hrunm hraw hstm halign hnb hcap (by omega) (by omega)
  have hmode : nextModeAt m input n thresh sm = nextModeAt m input n thresh s := by
    unfold nextModeAt; rw [e19, e24]
  rw [hmode] at hA
  unfold donePC at hA
  rw [ex0, e1, hL] at hA
  refine SepWP.weaken_pre (Entails.trans hent (Entails.of_eq_explicit ?_)) (SepWP.mono hA ?_)
  · ac_rfl
  rintro sf Pf _ _ ⟨arr', bm', r', thresh', stay', hentf, hls, f0, f1⟩
  refine ⟨arr', bm', r', thresh', stay', Entails.trans hentf (Entails.of_eq_explicit ?_), hls,
    f0.trans ex0, f1.trans e1⟩
  rw [hsplit]; ac_rfl

/-! ## 4. The space-padded tail block -/

theorem tail_iter_spec : TailIterSpec := by
  intro m base lut out bmap extra spv x18v buf thresh stay s F input n cap bcap rem arr bm r
    scratch hpc hrun hx0 hrem hn hrem1 hrem63 hst halign hscr hcap hbcap hsize
  have htl : (tailBytes input n).length = rem := by rw [tailBytes_length, hrem]
  have hpl : (padBlock (tailBytes input n)).length = 64 := padBlock_length _ (by omega)
  have hlt : input.size < 64 * (n + 1) := by omega
  have hsplit : bytesAt buf (inputBytes input) =
      (bytesAt buf ((inputBytes input).take (64 * n)) ∗
        bytesAt (buf + BitVec.ofNat 64 (64 * n)) (tailBytes input n)) := by
    have e : inputBytes input = (inputBytes input).take (64 * n) ++ tailBytes input n := by
      rw [tailBytes, List.take_append_drop]
    conv => lhs; rw [e]
    unfold bytesAt
    rw [pointsToBytes_append, List.length_take_of_le (by rw [inputBytes_length]; exact hn)]
  generalize bytesAt buf ((inputBytes input).take (64 * n)) = Q at hsplit
  generalize hL : LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay = L
  have hT := SepWP.frame_sepPost
    (F := Q ∗ L ∗ F)
    (tail_check_tail_spec m base s (buf + BitVec.ofNat 64 (64 * n)) spv rem
      (tailBytes input n) scratch (blockBytes input n) hrem1 hrem63 htl hscr
      (fun j hj => padBlock_tail_getElem input n hn hlt j hj) hpc hrun hx0 hst.sp halign)
  refine SepWP.weaken_pre (Entails.of_eq_explicit ?_) (SepWP.seq hT ?_)
  · rw [hsplit]; ac_rfl
  rintro sm Pm hpcm hrunm ⟨⟨hraw, m1, _, hfr⟩, hent⟩
  have hstm := loopState_of_tailFrame hst hfr
  have e19 : sm.readReg64 .x19 = s.readReg64 .x19 := hfr.2.1 .x19 (by simp [tailKeptGprs])
  have e24 : sm.readReg64 .x24 = s.readReg64 .x24 := hfr.2.1 .x24 (by simp [tailKeptGprs])
  have hnb : n < numBlocks input := by unfold numBlocks; omega
  have hA := process_spec m base lut out bmap extra spv x18v thresh stay sm
    (F ∗ Q ∗ bytesAt (buf + BitVec.ofNat 64 (64 * n)) (tailBytes input n) ∗
      bytesAt (spv + 64#64) (padBlock (tailBytes input n)) ∗ ((spv + 288#64) ↦₆₄ 0#64))
    input n cap bcap arr bm r hpcm hrunm hraw hstm halign hnb hcap (by omega) (by omega)
  have hmode : nextModeAt m input n thresh sm = nextModeAt m input n thresh s := by
    unfold nextModeAt; rw [e19, e24]
  rw [hmode] at hA
  have hnlt : (sm.readReg64 .x0).ult (sm.readReg64 .x1) = false := by
    rw [m1]; simp [BitVec.ult]
  unfold donePC at hA
  rw [hnlt, hL] at hA
  simp only [Bool.false_eq_true, ↓reduceIte] at hA
  refine SepWP.weaken_pre (Entails.trans hent (Entails.of_eq_explicit ?_)) (SepWP.mono hA ?_)
  · ac_rfl
  rintro sf Pf _ _ ⟨arr', bm', r', thresh', stay', hentf, hls, _, _⟩
  refine ⟨arr', bm', r', thresh', stay', padBlock (tailBytes input n), hpl,
    Entails.trans hentf (Entails.of_eq_explicit ?_), hls⟩
  rw [hsplit]; ac_rfl

end SimdJson.Proofs.IterAsm
