import SimdJson.Proofs.IterDefs
import SimdJson.Proofs.Stage1Top
import SimdJson.Proofs.DrainAsm
import SimdJson.Proofs.Stage1Final
import SimdJson.Proofs.Stage1Arith

/-!
# Whole-Function Correctness of `_simdjson_stage1_lut` (modulo the two iteration theorems)

Composes the entry, loop, tail, drain and return pieces into `stage1_correct_of_iters`, which
takes the per-iteration statements `FullIterSpec` and `TailIterSpec` (from `IterDefs`) as
hypotheses. The mode at each loop head depends on the run (adaptive returns to Mode 0), so every
piece is stated for an arbitrary mode `m`:

* `to_drain_spec`: tail check with `tail_rem = 0` → `.Ldrain_ring` with `DrainState … 0`.
* `finish_from_tail_check_spec`: tail check with `tail_rem = 0`, all blocks pushed → return.
* `tail_phase_spec`: optional padded tail block, then finish.
* `full_loop_spec`: induction over the remaining full blocks, then the tail phase → return.
* `stage1_correct_of_iters`: the whole function.
-/

namespace SimdJson.Proofs.Stage1Main

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Prog SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.Stage1Consts SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Bridge
open SimdJson.Proofs.Stage1Final SimdJson.Proofs.Stage1Arith SimdJson.Proofs.Stage1Mid
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf)
open SimdJson.Proofs.TailCopyAsm (bytesAt CalleeSaved calleeSavedPreserved frameSlots
  loopState_of_tailFrame tail_check_nobs_zero_spec tail_check_utf8_zero_spec
  tail_check_bs_zero_spec drain_ring_sync_spec)
open SimdJson.Proofs.IterDefs (FullIterSpec TailIterSpec FinalPost nextModeAt)
open SimdJson.Proofs.DrainAsm (drain_finish_spec)
open SimdJson.Proofs.Stage1Top (stage1_entry_spec stage1_entry_zero_spec)

/-! ## Tail check with nothing left → `.Ldrain_ring` -/

/-- From the tail check of any mode with the `tail_rem` cell `= 0`, reach `.Ldrain_ring` with
    the drain invariant at `k = 0`. -/
theorem to_drain_spec (m : Mode) (base : BitVec 64) (s : State) (F : SepProp)
    (input : ByteArray) (lut out bmap spv x18v thresh : BitVec 64) (n : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64)
    (hpc : s.pc = tailCheckPC base m) (hrun : s.status = .Running)
    (hst : LoopState m input lut out bmap spv x18v thresh n arr bm r s)
    (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.drain_ring) s
      (((spv + 288#64) ↦₆₄ 0#64) ∗ F)
      (sepPost (fun sf => DrainState input lut out spv x18v n 0 arr r sf)
        (((spv + 288#64) ↦₆₄ 0#64) ∗ F)) := by
  cases m with
  | nobs =>
    have h := SepWP.frame_sepPost (F := F) (tail_check_nobs_zero_spec base s spv hpc hrun hst.sp halign)
    refine SepWP.mono h ?_
    rintro sf Pf _ _ ⟨⟨_, _, _, _, hfr, _⟩, hent⟩
    exact ⟨drainState_of_nobs (loopState_of_tailFrame hst hfr), hent⟩
  | bs =>
    have h := SepWP.frame_sepPost (F := F) (tail_check_bs_zero_spec base s spv hpc hrun hst.sp halign)
    refine SepWP.mono h ?_
    rintro sf Pf _ _ ⟨⟨_, _, _, _, hfr, _⟩, hent⟩
    exact ⟨drainState_of_bs (loopState_of_tailFrame hst hfr), hent⟩
  | utf8 =>
    have h := SepWP.frame_sepPost (F := F)
      (tail_check_utf8_zero_spec base s spv hpc hrun hst.sp halign)
    refine SepWP.seq h ?_
    rintro sm Pm hpcm hrunm ⟨⟨_, _, _, _, hfr, _⟩, hent⟩
    refine SepWP.weaken_pre hent ?_
    exact drain_ring_sync_spec base sm _ input lut out bmap spv x18v thresh n arr bm r hpcm hrunm
      (loopState_of_tailFrame hst hfr)

/-! ## Tail check with nothing left → return -/

/-- From the tail check of any mode with every block pushed and the `tail_rem` cell `= 0`,
    the code drains the ring and returns with `FinalPost`. -/
theorem finish_from_tail_check_spec (m : Mode) (base : BitVec 64) (s : State)
    (input : ByteArray) (buf lut out bmap extra spi spv x18v thresh stay : BitVec 64)
    (cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64)
    (scratch : List (BitVec 8)) (c : CalleeSaved)
    (hpc : s.pc = tailCheckPC base m) (hrun : s.status = .Running)
    (hst : LoopState m input lut out bmap spv x18v thresh (numBlocks input) arr bm r s)
    (hspv : spv = spi - 304#64) (halign : spv &&& 0xf#64 = 0#64)
    (hsize : input.size < 2 ^ 31) (hcap : input.size + 8 ≤ cap) (hscr : scratch.length = 64) :
    SepWP (stage1WordsProgram base) c.x30 s
      (bytesAt buf (inputBytes input) ∗
        LoopMem input lut out bmap extra spv cap bcap (numBlocks input) arr bm r thresh stay ∗
        bytesAt (spv + 64#64) scratch ∗ ((spv + 288#64) ↦₆₄ 0#64) ∗ frameSlots spv c)
      (FinalPost input buf lut out bmap extra spi x18v cap bcap c) := by
  subst hspv
  have h1 := to_drain_spec m base s
    (bytesAt buf (inputBytes input) ∗
      LoopMem input lut out bmap extra (spi - 304#64) cap bcap (numBlocks input) arr bm r thresh
        stay ∗
      bytesAt (spi - 304#64 + 64#64) scratch ∗ frameSlots (spi - 304#64) c)
    input lut out bmap (spi - 304#64) x18v thresh (numBlocks input) arr bm r hpc hrun hst halign
  refine SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) (SepWP.seq h1 ?_)
  rintro sm Pm hpcm hrunm ⟨hd, hent⟩
  have h2 := drain_finish_spec base sm
    (bytesAt buf (inputBytes input) ∗ u64Buf bmap bcap bm ∗
      extraMem extra bmap (firstBsUpTo input (numBlocks input)) ∗
      ((spi - 304#64 + 32#64) ↦₆₄ bmap) ∗ ((spi - 304#64 + 40#64) ↦₆₄ extra) ∗
      ((spi - 304#64 + 48#64) ↦₆₄ thresh) ∗ ((spi - 304#64 + 56#64) ↦₆₄ stay) ∗
      bytesAt (spi - 304#64 + 64#64) scratch ∗ ((spi - 304#64 + 288#64) ↦₆₄ 0#64))
    input lut out spi (spi - 304#64) x18v cap arr r c hpcm hrunm hd rfl halign (by omega) hcap
  refine SepWP.weaken_pre (Entails.trans hent (Entails.of_eq (by
    unfold LoopMem s1xStack; ac_rfl))) (SepWP.mono h2 ?_)
  rintro sf Pf _ _ ⟨arr', hentf, h0, hw, hsp, h18, hcs⟩
  refine ⟨arr', bm, r, scratch, 0#64, bmap, extra, thresh, stay, out, hscr, ?_, h0, hw, ?_, hsp,
    h18, hcs⟩
  · rw [← firstBsUpTo_numBlocks input hsize]
    exact Entails.trans hentf (Entails.of_eq (by unfold s1xStack; ac_rfl))
  · intro b hb
    rw [hst.bmapWritten b hb, blockBsMask_blockBytes_eq_bsBitmapWord]

/-! ## Tail phase: optional padded tail block, then finish -/

/-- From the tail check of mode `m` with all `n = size / 64` full blocks done and the
    `tail_rem` cell holding `size % 64`: process the space-padded tail block if `64 ∤ size`,
    then drain and return. -/
theorem tail_phase_spec (htail : TailIterSpec) (m : Mode) (base : BitVec 64) (s : State)
    (input : ByteArray) (buf lut out bmap extra spi spv x18v thresh stay : BitVec 64)
    (n cap bcap : Nat) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64)
    (scratch : List (BitVec 8)) (c : CalleeSaved)
    (hn : input.size / 64 = n)
    (hpc : s.pc = tailCheckPC base m) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * n))
    (hst : LoopState m input lut out bmap spv x18v thresh n arr bm r s)
    (hspv : spv = spi - 304#64) (halign : spv &&& 0xf#64 = 0#64)
    (hsize : input.size < 2 ^ 31) (hcap : input.size + 8 ≤ cap)
    (hbcap : numBlocks input ≤ bcap) (hscr : scratch.length = 64) :
    SepWP (stage1WordsProgram base) c.x30 s
      (bytesAt buf (inputBytes input) ∗
        LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗
        bytesAt (spv + 64#64) scratch ∗
        ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 (input.size % 64)) ∗ frameSlots spv c)
      (FinalPost input buf lut out bmap extra spi x18v cap bcap c) := by
  by_cases hrem : input.size % 64 = 0
  · have hnb : numBlocks input = n := by rw [numBlocks_of_dvd input hrem, hn]
    have hst' : LoopState m input lut out bmap spv x18v thresh (numBlocks input) arr bm r s := by
      rw [hnb]; exact hst
    rw [hrem, ← hnb]
    exact finish_from_tail_check_spec m base s input buf lut out bmap extra spi spv x18v thresh
      stay cap bcap arr bm r scratch c hpc hrun hst' hspv halign hsize hcap hscr
  · have hnb : numBlocks input = n + 1 := by rw [numBlocks_of_not_dvd input hrem, hn]
    have ht := htail m base lut out bmap extra spv x18v buf thresh stay s (frameSlots spv c)
      input n cap bcap (input.size % 64) arr bm r scratch hpc hrun hx0 (by omega) (by omega)
      (by omega) (by omega) hst halign hscr hcap hbcap hsize
    refine SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) (SepWP.seq ht ?_)
    rintro sm Pm hpcm hrunm ⟨arr', bm', r', thresh', stay', scratch', hscr', hent, hstm⟩
    rw [← hnb] at hstm hent
    have hfin := finish_from_tail_check_spec (nextModeAt m input n thresh s) base sm input buf lut
      out bmap extra spi spv x18v thresh' stay' cap bcap arr' bm' r' scratch' c hpcm hrunm hstm
      hspv halign hsize hcap hscr'
    exact SepWP.weaken_pre (Entails.trans hent (Entails.of_eq (by ac_rfl))) hfin

/-! ## The loop over full blocks, then the tail phase -/

/-- From the loop head of any mode `m` with `n < size / 64` blocks done, the code runs all
    remaining full blocks, the tail phase, the drain, and returns with `FinalPost`. -/
theorem full_loop_spec (hfull : FullIterSpec) (htail : TailIterSpec)
    (base lut out bmap extra spi spv x18v buf : BitVec 64)
    (input : ByteArray) (cap bcap : Nat) (c : CalleeSaved)
    (hcap : input.size + 8 ≤ cap) (hbcap : numBlocks input ≤ bcap)
    (hsize : input.size < 2 ^ 31)
    (hwrap : buf.toNat + input.size < 2 ^ 64)
    (hspv : spv = spi - 304#64) (halign : spv &&& 0xf#64 = 0#64) :
    ∀ (k n : Nat) (m : Mode) (s : State) (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
      (r : Fin 4 → BitVec 64) (thresh stay : BitVec 64) (scratch : List (BitVec 8)),
      n + k + 1 = input.size / 64 →
      s.pc = loopHeadPC base m → s.status = .Running →
      s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * n) →
      s.readReg64 .x1 = buf + BitVec.ofNat 64 (64 * (input.size / 64)) →
      LoopState m input lut out bmap spv x18v thresh n arr bm r s →
      scratch.length = 64 →
      SepWP (stage1WordsProgram base) c.x30 s
        (bytesAt buf (inputBytes input) ∗
          LoopMem input lut out bmap extra spv cap bcap n arr bm r thresh stay ∗
          bytesAt (spv + 64#64) scratch ∗
          ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 (input.size % 64)) ∗ frameSlots spv c)
        (FinalPost input buf lut out bmap extra spi x18v cap bcap c) := by
  intro k
  induction k with
  | zero =>
    intro n m s arr bm r thresh stay scratch hn hpc hrun hx0 hx1 hst hscr
    have h := hfull m base lut out bmap extra spv x18v buf thresh stay s
      (bytesAt (spv + 64#64) scratch ∗
        ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 (input.size % 64)) ∗ frameSlots spv c)
      input n cap bcap arr bm r hpc hrun hx0 (by omega) hst halign hcap hbcap hsize
    have hN : n + 1 = input.size / 64 := by omega
    rw [hx1, ← hN, ult_block_ptr buf (n + 1) (n + 1) (by omega) (Nat.le_refl _)] at h
    simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    refine SepWP.seq h ?_
    rintro sm Pm hpcm hrunm ⟨arr', bm', r', thresh', stay', hent, hst', h0, _⟩
    have ht := tail_phase_spec htail (nextModeAt m input n thresh s) base sm input buf lut out
      bmap extra spi spv x18v thresh' stay' (n + 1) cap bcap arr' bm' r' scratch c hN.symm hpcm
      hrunm h0 hst' hspv halign hsize hcap hbcap hscr
    exact SepWP.weaken_pre hent ht
  | succ k ih =>
    intro n m s arr bm r thresh stay scratch hn hpc hrun hx0 hx1 hst hscr
    have h := hfull m base lut out bmap extra spv x18v buf thresh stay s
      (bytesAt (spv + 64#64) scratch ∗
        ((spv + 288#64) ↦₆₄ BitVec.ofNat 64 (input.size % 64)) ∗ frameSlots spv c)
      input n cap bcap arr bm r hpc hrun hx0 (by omega) hst halign hcap hbcap hsize
    have hlt : n + 1 < input.size / 64 := by omega
    rw [hx1, ult_block_ptr buf (n + 1) (input.size / 64) (by omega) (by omega)] at h
    simp only [hlt, decide_true, ↓reduceIte] at h
    refine SepWP.seq h ?_
    rintro sm Pm hpcm hrunm ⟨arr', bm', r', thresh', stay', hent, hst', h0, h1⟩
    refine SepWP.weaken_pre hent ?_
    exact ih (n + 1) (nextModeAt m input n thresh s) sm arr' bm' r' thresh' stay' scratch
      (by omega) hpcm hrunm h0 h1 hst' hscr

/-! ## Whole-function theorem -/

/-- **Correctness of `_simdjson_stage1_lut`, given the two per-iteration theorems.** Called per
    the C ABI with `x0 = buf`, `x1 = input.size`, `x2 = out`, `x3 = lut`, `x4 = extra` (whose
    first word points at the backslash bitmap `bmap`), on an input of fewer than `2^31` bytes
    that does not wrap the address space, with an output buffer of at least `input.size + 8`
    `uint32_t`s, a bitmap of at least `numBlocks input` words, the lookup table at `lut`, and a
    16-byte-aligned stack with a 304-byte frame below `sp`, the machine code returns to the
    caller's `x30` in a state satisfying `FinalPost`. -/
theorem stage1_correct_of_iters (hfull : FullIterSpec) (htail : TailIterSpec)
    (base : BitVec 64) (s : State) (input : ByteArray)
    (spi buf out lut extra bmap bsOld remOld s32 s40 s48 s56 s296 : BitVec 64) (cap bcap : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (scratch : List (BitVec 8)) (rOld : Fin 4 → BitVec 64) (old : CalleeSaved)
    (hpc : s.pc = base) (hrun : s.status = .Running)
    (hsp : s.sp = spi) (halign : spi &&& 0xf#64 = 0#64)
    (hx0 : s.readReg64 .x0 = buf) (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 input.size)
    (hx2 : s.readReg64 .x2 = out) (hx3 : s.readReg64 .x3 = lut)
    (hx4 : s.readReg64 .x4 = extra)
    (hsize : input.size < 2 ^ 31) (hwrap : buf.toNat + input.size < 2 ^ 64)
    (hcap : input.size + 8 ≤ cap) (hbcap : numBlocks input ≤ bcap)
    (hscr : scratch.length = 64) :
    SepWP (stage1WordsProgram base) (s.readReg64 .x30) s
      (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        u64Buf bmap bcap bm ∗ extraMem extra bmap bsOld ∗
        ringMem (spi - 304#64) rOld ∗ bytesAt (spi - 304#64 + 64#64) scratch ∗
        ((spi - 304#64 + 288#64) ↦₆₄ remOld) ∗ s1xStack (spi - 304#64) s32 s40 s48 s56 s296 ∗
        frameSlots (spi - 304#64) old)
      (FinalPost input buf lut out bmap extra spi (s.readReg64 .x18) cap bcap
        (CalleeSaved.ofState s)) := by
  have halign' : (spi - 304#64) &&& 0xf#64 = 0#64 := by bv_decide
  have hpc0 : s.pc = base + Stage1Labels.simdjson_stage1_lut := by rw [hpc]; simp
  by_cases hzero : input.size = 0
  · -- empty input: prologue → `.Lret_zero` → return
    have h := SepWP.frame_sepPost
      (F := bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        u64Buf bmap bcap bm ∗
        ringMem (spi - 304#64) rOld ∗ bytesAt (spi - 304#64 + 64#64) scratch ∗
        ((spi - 304#64 + 288#64) ↦₆₄ remOld))
      (stage1_entry_zero_spec base s input spi buf extra bmap bsOld s32 s40 s48 s56 s296 old
        hpc0 hrun hsp halign hx0 hx1 hx4 hzero)
    refine SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) (SepWP.mono h ?_)
    rintro sf Pf _ _ ⟨⟨h0, hspf, h18, hcs⟩, hent⟩
    have hnb : numBlocks input = 0 := by unfold numBlocks; omega
    have hfb : firstBsBlockOffset input = (-1 : BitVec 64) := by
      rw [← firstBsUpTo_numBlocks input hsize, hnb]; rfl
    refine ⟨arr, bm, rOld, scratch, remOld, bmap, extra, 2#64, buf, s296, hscr,
      Entails.trans hent (Entails.of_eq (by rw [hfb]; ac_rfl)), h0, ?_, ?_, hspf, h18, hcs⟩
    · refine written_eq_indices input arr ?_
      intro j hj
      rw [hnb] at hj
      simp [stage1Blocks] at hj
    · intro b hb; omega
  · -- non-empty input: entry → (full-block loop) → tail phase
    have hentry := SepWP.frame_sepPost
      (F := bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        u64Buf bmap bcap bm ∗ bytesAt (spi - 304#64 + 64#64) scratch)
      (stage1_entry_spec base s input spi buf out lut extra bmap bsOld s32 s40 s48 s56 s296
        remOld rOld old arr bm hpc0 hrun hsp halign hx0 hx1 hx2 hx3 hx4 (by omega) hwrap)
    have hmem : ∀ (X : SepProp),
        ((ringMem (spi - 304#64) ringZero ∗
            frameSlots (spi - 304#64) (CalleeSaved.ofState s) ∗
            s1xStack (spi - 304#64) bmap extra 2#64 buf out ∗
            extraMem extra bmap (-1 : BitVec 64) ∗ X) ∗
          (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
            u64Buf bmap bcap bm ∗ bytesAt (spi - 304#64 + 64#64) scratch)) =
        (bytesAt buf (inputBytes input) ∗
          LoopMem input lut out bmap extra (spi - 304#64) cap bcap 0 arr bm ringZero 2#64 buf ∗
          bytesAt (spi - 304#64 + 64#64) scratch ∗ X ∗
          frameSlots (spi - 304#64) (CalleeSaved.ofState s)) := by
      intro X
      unfold LoopMem
      rw [show firstBsUpTo input 0 = (-1 : BitVec 64) from rfl]
      ac_rfl
    by_cases h64 : 64 ≤ input.size
    · rw [if_pos h64] at hentry
      refine SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) (SepWP.seq hentry ?_)
      rintro sm Pm hpcm hrunm ⟨⟨hst0, hx0m, hx1m⟩, hent⟩
      have hloop := full_loop_spec hfull htail base lut out bmap extra spi (spi - 304#64)
        (s.readReg64 .x18) buf input cap bcap (CalleeSaved.ofState s) hcap hbcap hsize hwrap rfl
        halign' (input.size / 64 - 1) 0 .nobs sm arr bm ringZero 2#64 buf scratch (by omega)
        hpcm hrunm (by rw [hx0m]; simp) hx1m hst0 hscr
      exact SepWP.weaken_pre (Entails.trans hent (Entails.of_eq (hmem _))) hloop
    · rw [if_neg h64] at hentry
      have hN0 : input.size / 64 = 0 := by omega
      refine SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) (SepWP.seq hentry ?_)
      rintro sm Pm hpcm hrunm ⟨⟨hst0, hx0m, _⟩, hent⟩
      have ht := tail_phase_spec htail .nobs base sm input buf lut out bmap extra spi
        (spi - 304#64) (s.readReg64 .x18) 2#64 buf 0 cap bcap arr bm ringZero scratch
        (CalleeSaved.ofState s) hN0 hpcm hrunm (by rw [hx0m]; simp) hst0 rfl halign' hsize hcap
        hbcap hscr
      exact SepWP.weaken_pre (Entails.trans hent (Entails.of_eq (hmem _))) ht

end SimdJson.Proofs.Stage1Main
