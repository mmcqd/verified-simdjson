import SimdJson.Proofs.TailCopyAsm
import SimdJson.Proofs.SetupLoopAsm
import SimdJson.Proofs.Stage1Final
import SimdJson.Proofs.Stage1Arith

/-!
# Function-Entry Composition of `_simdjson_stage1_lut`

Glues the prologue and constant-setup block theorems into whole-entry statements over
`stage1WordsProgram base`:

* `stage1_entry_spec`: non-empty input, function entry → first loop head (`.Lmain_loop`) or
  `.Ltail_check_nobs`, establishing `LoopState .nobs … 0 arr ringZero`.
* `stage1_entry_zero_spec`: empty input, function entry → return address with
  `x0 = stage1Ret input` (`= 0`).
-/

namespace SimdJson.Proofs.Stage1Top

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop SimdJson.Proofs.Stage1Ring
open SimdJson.Proofs.Utf8State SimdJson.Proofs.Stage1Final SimdJson.Proofs.Stage1Arith
open SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.TailCopyAsm SimdJson.Proofs.SetupLoopAsm

/-! ## Pure facts -/

/-- The specified return value on empty input is `0`. -/
theorem stage1Ret_of_size_zero (input : ByteArray) (hzero : input.size = 0) :
    stage1Ret input = 0#64 := by
  have hn : numBlocks input = 0 := by unfold numBlocks; omega
  have hv : isValidUtf8 input = true := by
    rw [← klRun_blocksList, hn]; show Stage1Math.klRun [] = true; decide
  have hg := stage1IndexGlobal_eq_blocks input
  rw [hn] at hg
  unfold stage1Ret
  rw [hv, hg]
  rfl

/-- The loop-entry test `cmp x0, x1; b.hs` on `x1 = buf + (size & ~63)`. -/
private theorem entry_test (buf : BitVec 64) (input : ByteArray)
    (hwrap : buf.toNat + input.size < 2 ^ 64) :
    buf.ult (buf + (BitVec.ofNat 64 input.size &&& ~~~63#64)) = decide (64 ≤ input.size) := by
  rw [and_not63 input.size (by omega)]
  have h := ult_block_ptr buf 0 (input.size / 64) (by omega) (Nat.zero_le _)
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h
  rw [h]
  exact decide_eq_decide.mpr (by omega)

/-! ## Entry: prologue + constant setup -/

/-- From the function entry (non-empty input) to the first loop head `.Lmain_loop` (if there is
    at least one full block) or `.Ltail_check_nobs`, with the loop invariant at `n = 0`: the
    prologue stashes the bitmap pointer (`[x4]`), the `extra` pointer and `out` on the stack,
    sets `bs_start` (`[x4 + 8]`) to `-1` and the streak threshold to `2`. -/
theorem stage1_entry_spec (base : BitVec 64) (s : State) (input : ByteArray)
    (spi buf out lut extra bmap bsStartOld s32Old s40Old s48Old s56Old s296Old remOld : BitVec 64)
    (rOld : Fin 4 → BitVec 64) (old : CalleeSaved)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64)
    (hpc : s.pc = base + Stage1Labels.simdjson_stage1_lut) (hrun : s.status = .Running)
    (hsp : s.sp = spi) (halign : spi &&& 0xf#64 = 0#64)
    (hx0 : s.readReg64 .x0 = buf) (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 input.size)
    (hx2 : s.readReg64 .x2 = out) (hx3 : s.readReg64 .x3 = lut)
    (hx4 : s.readReg64 .x4 = extra)
    (hpos : 0 < input.size) (hwrap : buf.toNat + input.size < 2 ^ 64) :
    SepWP (stage1WordsProgram base)
      (if 64 ≤ input.size then base + Stage1Labels.main_loop
        else base + Stage1Labels.tail_check_nobs) s
      (ringMem (spi - 304#64) rOld ∗ frameSlots (spi - 304#64) old ∗
        s1xStack (spi - 304#64) s32Old s40Old s48Old s56Old s296Old ∗
        extraMem extra bmap bsStartOld ∗
        ((spi - 304#64 + 288#64) ↦₆₄ remOld))
      (sepPost (fun sf =>
          LoopState .nobs input lut out bmap (spi - 304#64) (s.readReg64 .x18) 2#64 0 arr bm
            ringZero sf ∧
          sf.readReg64 .x0 = buf ∧
          sf.readReg64 .x1 = buf + BitVec.ofNat 64 (64 * (input.size / 64)))
        (ringMem (spi - 304#64) ringZero ∗ frameSlots (spi - 304#64) (CalleeSaved.ofState s) ∗
          s1xStack (spi - 304#64) bmap extra 2#64 buf out ∗
          extraMem extra bmap (-1 : BitVec 64) ∗
          ((spi - 304#64 + 288#64) ↦₆₄ BitVec.ofNat 64 (input.size % 64)))) := by
  have hlen : BitVec.ofNat 64 input.size ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at this
    omega
  have h1 := stage1_prologue_save_spec base s spi buf (BitVec.ofNat 64 input.size) out lut
    extra bmap bsStartOld s32Old s40Old s48Old s56Old s296Old remOld rOld old hpc hrun hsp halign
    hx0 hx1 hlen hx2 hx3 hx4
  refine SepWP.seq h1 ?_
  intro sm Pm hpcm hrunm hmid
  obtain ⟨⟨hsp', h0, h1', h2, _, _, h16, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
    h29, h30, _⟩, hent⟩ := hmid
  rw [and_63] at hent
  have hs := stage1_setup_spec base sm Pm lut hpcm hrunm h28 h27 h30 h20 h25 h29
  rw [h0, h1', entry_test buf input hwrap] at hs
  have hs' : SepWP (stage1WordsProgram base)
      (if 64 ≤ input.size then base + Stage1Labels.main_loop
        else base + Stage1Labels.tail_check_nobs) sm Pm (sepPost (SetupPost lut sm) Pm) := by
    by_cases h64 : 64 ≤ input.size
    · simpa [h64] using hs
    · simpa [h64] using hs
  refine SepWP.mono hs' ?_
  intro sf Pf _ _ hfin
  obtain ⟨⟨hc, hv11, hv12, hv13, hv14, hv15, hv29, hv30, hfsp, hg, _⟩, hentf⟩ := hfin
  have gk : ∀ r, r ∈ setupGprs → sf.readReg64 r = sm.readReg64 r := hg
  have g16 := (gk .x16 (by simp [setupGprs])).trans h16
  refine ⟨⟨⟨hc, hfsp.trans hsp', (gk _ (by simp [setupGprs])).trans h18, by decide, by decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (gk _ (by simp [setupGprs])).trans h0, ?_⟩, Entails.trans hentf hent⟩
  · rw [(gk _ (by simp [setupGprs])).trans h21]; rfl
  · rw [(gk _ (by simp [setupGprs])).trans h22]; rfl
  · rw [(gk _ (by simp [setupGprs])).trans h23]; rfl
  · rw [g16]; exact ringState_init input
  · rw [(gk _ (by simp [setupGprs])).trans h2]
    simp [stage1Blocks]
  · intro j hj
    simp [stage1Blocks] at hj
  · intro b hb; omega
  · refine ⟨hv11, hv29, hv30, hv14, hv15, ?_, (gk _ (by simp [setupGprs])).trans h19, rfl,
      (gk _ (by simp [setupGprs])).trans h24, ?_⟩
    · rw [(gk _ (by simp [setupGprs])).trans h26]; simp
    · rw [hv12, hv13]; exact utf8Inv_init
  · rw [(gk _ (by simp [setupGprs])).trans h1', and_not63 input.size (by omega)]

/-! ## Entry on empty input: prologue → `.Lret_zero` → return -/

/-- From the function entry with `input.size = 0` straight to the return address, returning
    `stage1Ret input` (`= 0`) with `sp`, `x18` and the callee-saved registers restored. The
    prologue has already set `bs_start` (`[x4 + 8]`) to `-1` and written four of the stack
    slots. -/
theorem stage1_entry_zero_spec (base : BitVec 64) (s : State) (input : ByteArray)
    (spi buf extra bmap bsStartOld s32Old s40Old s48Old s56Old s296Old : BitVec 64)
    (old : CalleeSaved)
    (hpc : s.pc = base + Stage1Labels.simdjson_stage1_lut) (hrun : s.status = .Running)
    (hsp : s.sp = spi) (halign : spi &&& 0xf#64 = 0#64)
    (hx0 : s.readReg64 .x0 = buf)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 input.size) (hx4 : s.readReg64 .x4 = extra)
    (hzero : input.size = 0) :
    SepWP (stage1WordsProgram base) (s.readReg64 .x30) s
      (frameSlots (spi - 304#64) old ∗
        s1xStack (spi - 304#64) s32Old s40Old s48Old s56Old s296Old ∗
        extraMem extra bmap bsStartOld)
      (sepPost (fun sf => sf.readReg64 .x0 = stage1Ret input ∧ sf.sp = spi ∧
          sf.readReg64 .x18 = s.readReg64 .x18 ∧
          calleeSavedPreserved (CalleeSaved.ofState s) sf)
        (frameSlots (spi - 304#64) (CalleeSaved.ofState s) ∗
          s1xStack (spi - 304#64) bmap extra 2#64 buf s296Old ∗
          extraMem extra bmap (-1 : BitVec 64))) := by
  rw [hzero] at hx1
  have h1 := stage1_prologue_save_zero_spec base s spi buf extra bmap bsStartOld s32Old s40Old
    s48Old s56Old s296Old old hpc hrun hsp halign hx0 hx1 hx4
  refine SepWP.seq h1 ?_
  intro sm Pm hpcm hrunm ⟨⟨msp, m18⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  have halign' : (spi - 304#64) &&& 0xf#64 = 0#64 := by bv_decide
  have h2 := SepWP.frame_sepPost
    (F := s1xStack (spi - 304#64) bmap extra 2#64 buf s296Old ∗
      extraMem extra bmap (-1 : BitVec 64))
    (ret_zero_spec base sm (spi - 304#64) (CalleeSaved.ofState s) hpcm hrunm msp halign')
  refine SepWP.mono h2 ?_
  intro sf Pf _ _ ⟨⟨f0, fsp, f18, frest⟩, hentf⟩
  refine ⟨⟨?_, ?_, f18.trans m18, frest⟩, hentf⟩
  · rw [f0, stage1Ret_of_size_zero input hzero]
  · rw [fsp]; bv_omega

end SimdJson.Proofs.Stage1Top
