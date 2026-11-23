import SimdJson.Proofs.IterAsm
import SimdJson.Proofs.Stage1Final
import SimdJson.Proofs.Stage1Arith

/-!
# Whole-Function Correctness of `_simdjson_stage1_lut`

Loop induction over the per-iteration theorems of `IterAsm`, then the top-level theorem
`stage1_correct`: from the function entry the machine code returns to the caller with

* `x0 = stage1Ret input` (`-2` invalid UTF-8, `-1` unclosed string, else the index count),
* the output buffer holding exactly `(stage1IndexGlobal input).indices`,
* `sp`, `x18` and the AAPCS64 callee-saved registers restored, and
* the input buffer and the lookup table unchanged.
-/

namespace SimdJson.Proofs.Stage1Main

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop SimdJson.Proofs.Stage1Bridge
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf)
open SimdJson.Proofs.TailCopyAsm (bytesAt CalleeSaved frameSlots stage1Result
  stage1_tail_check_finish_spec stage1_finish_epilogue_spec)
open SimdJson.Proofs.IterAsm SimdJson.Proofs.Stage1Final SimdJson.Proofs.Stage1Arith
open SimdJson.Proofs.Stage1Top
open SimdJson.Proofs.Utf8Asm (utf8Inv_init)

/-! ## Vocabulary -/

/-- The AAPCS64 callee-saved registers hold the values recorded in `c`: `x19..x30` exactly and
    `d8..d15` (the low halves of `v8..v15`; the high halves are zeroed by `ldp d`). -/
def CalleeRestored (c : CalleeSaved) (sf : State) : Prop :=
  sf.readReg64 .x19 = c.x19 ∧
  sf.readReg64 .x20 = c.x20 ∧
  sf.readReg64 .x21 = c.x21 ∧
  sf.readReg64 .x22 = c.x22 ∧
  sf.readReg64 .x23 = c.x23 ∧
  sf.readReg64 .x24 = c.x24 ∧
  sf.readReg64 .x25 = c.x25 ∧
  sf.readReg64 .x26 = c.x26 ∧
  sf.readReg64 .x27 = c.x27 ∧
  sf.readReg64 .x28 = c.x28 ∧
  sf.readReg64 .x29 = c.x29 ∧
  sf.readReg64 .x30 = c.x30 ∧
  sf.readVReg128 8#5 = c.d8.zeroExtend 128 ∧
  sf.readVReg128 9#5 = c.d9.zeroExtend 128 ∧
  sf.readVReg128 10#5 = c.d10.zeroExtend 128 ∧
  sf.readVReg128 11#5 = c.d11.zeroExtend 128 ∧
  sf.readVReg128 12#5 = c.d12.zeroExtend 128 ∧
  sf.readVReg128 13#5 = c.d13.zeroExtend 128 ∧
  sf.readVReg128 14#5 = c.d14.zeroExtend 128 ∧
  sf.readVReg128 15#5 = c.d15.zeroExtend 128

/-- Postcondition of the whole function at the return address. `spv` is the callee's stack
    pointer (`sp_entry - 224`), `x18v` the entry value of `x18`, `c` the entry values of the
    callee-saved registers. -/
def FinalPost (input : ByteArray) (buf lut out spv x18v : BitVec 64) (cap : Nat)
    (c : CalleeSaved) : State → SepProp → Prop :=
  fun sf Pf => ∃ (arr' : Nat → BitVec 32) (scratch' : List (BitVec 8)),
    (Pf ⊢ bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗
      bytesAt spv scratch' ∗ frameSlots spv c) ∧
    sf.readReg64 .x0 = stage1Ret input ∧
    (∀ j (hj : j < (stage1IndexGlobal input).indices.size),
      arr' j = BitVec.ofNat 32 ((stage1IndexGlobal input).indices[j])) ∧
    sf.sp = spv + 224#64 ∧
    sf.readReg64 .x18 = x18v ∧
    CalleeRestored c sf

/-! ## The loop over full blocks -/

/-- From the loop head with `n < size / 64` blocks done, the loop runs all remaining full
    blocks and falls through to `.Ltail_check`. -/
theorem stage1_full_loop_spec (base lut out spv x18v buf : BitVec 64) (F : SepProp)
    (input : ByteArray) (cap : Nat) (hcap : input.size + 8 ≤ cap)
    (hwrap : buf.toNat + input.size < 2 ^ 64) :
    ∀ (k n : Nat) (s : State) (arr : Nat → BitVec 32),
      n + k + 1 = input.size / 64 →
      s.pc = base + Stage1Labels.main_loop → s.status = .Running →
      s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * n) →
      s.readReg64 .x1 = buf + BitVec.ofNat 64 (64 * (input.size / 64)) →
      LoopState input lut out spv x18v n arr s →
      SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check) s
        (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ F)
        (fun sf Pf => ∃ arr' : Nat → BitVec 32,
          (Pf ⊢ bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗ F) ∧
          LoopState input lut out spv x18v (input.size / 64) arr' sf ∧
          sf.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * (input.size / 64)) ∧
          sf.readReg64 .x26 = s.readReg64 .x26) := by
  intro k
  induction k with
  | zero =>
    intro n s arr hn hpc hrun hx0 hx1 hst
    have hc : (stage1Blocks input (n + 1)).1.length + 8 ≤ cap := by
      have := stage1Blocks_length_le input (n + 1) (by unfold numBlocks; omega)
      omega
    have h := stage1_full_iter_spec base lut out spv x18v buf s F input n cap arr hpc hrun hx0
      (by omega) hst hc
    have hN : n + 1 = input.size / 64 := by omega
    rw [hx1, hN, ult_block_ptr buf (input.size / 64) (input.size / 64) (by omega)
      (Nat.le_refl _)] at h
    simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte] at h
    refine SepWP.mono h ?_
    rintro sf Pf _ _ ⟨arr', hent, hst', h0, _, h26⟩
    exact ⟨arr', hent, hst', h0, h26⟩
  | succ k ih =>
    intro n s arr hn hpc hrun hx0 hx1 hst
    have hc : (stage1Blocks input (n + 1)).1.length + 8 ≤ cap := by
      have := stage1Blocks_length_le input (n + 1) (by unfold numBlocks; omega)
      omega
    have h := stage1_full_iter_spec base lut out spv x18v buf s F input n cap arr hpc hrun hx0
      (by omega) hst hc
    have hlt : n + 1 < input.size / 64 := by omega
    rw [hx1, ult_block_ptr buf (n + 1) (input.size / 64) (by omega) (by omega)] at h
    simp only [hlt, decide_true, ↓reduceIte] at h
    refine SepWP.seq h ?_
    rintro sm Pm hpcm hrunm ⟨arr', hent, hst', h0, h1, h26⟩
    refine SepWP.weaken_pre hent ?_
    have h2 := ih (n + 1) sm arr' (by omega) hpcm hrunm h0 h1 hst'
    refine SepWP.mono h2 ?_
    rintro sf Pf _ _ ⟨arr'', hent', hst'', h0', h26'⟩
    exact ⟨arr'', hent', hst'', h0', h26'.trans h26⟩

/-! ## Finish: `.Ltail_check` with no tail left, `.Lfinish`, epilogue -/

/-- With every block processed (`x26 = 0`, invariant at `numBlocks input`), the code returns
    the specified value and restores the callee-saved state. -/
theorem stage1_finish_spec (base lut out spv x18v : BitVec 64) (s : State) (G : SepProp)
    (input : ByteArray) (arr : Nat → BitVec 32) (c : CalleeSaved)
    (hpc : s.pc = base + Stage1Labels.tail_check) (hrun : s.status = .Running)
    (hx26 : s.readReg64 .x26 = 0#64)
    (hst : LoopState input lut out spv x18v (numBlocks input) arr s)
    (halign : spv &&& 0xf#64 = 0#64) (hsize : input.size < 2 ^ 32) :
    SepWP (stage1WordsProgram base) c.x30 s (frameSlots spv c ∗ G)
      (sepPost (fun sf => sf.readReg64 .x0 = stage1Ret input ∧ sf.sp = spv + 224#64 ∧
          sf.readReg64 .x18 = x18v ∧ CalleeRestored c sf) (frameSlots spv c ∗ G)) := by
  have h1 := stage1_tail_check_finish_spec base s hpc hrun hx26
  have h1' := SepWP.frame_sepPost h1 (F := frameSlots spv c ∗ G)
  rw [emp_sepConj] at h1'
  refine SepWP.seq h1' ?_
  rintro sm Pm hpcm hrunm ⟨⟨hspm, hg, hv, _⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  have h2 := stage1_finish_epilogue_spec base sm spv c (sm.readVReg128 12#5)
    (sm.readReg64 .x24) (sm.readReg64 .x22) (sm.readReg64 .x2) (sm.readReg64 .x19)
    hpcm hrunm (hspm.trans hst.sp) halign rfl rfl rfl rfl rfl
  have h2' := SepWP.frame_sepPost h2 (F := G)
  refine SepWP.mono h2' ?_
  rintro sf Pf _ _ ⟨⟨h0, hsp', h18, hrest⟩, hentf⟩
  refine ⟨⟨?_, hsp', ?_, hrest⟩, hentf⟩
  · rw [h0]
    refine stage1Result_eq_stage1Ret input out _ (sm.readVReg128 13#5) _ _ _ _ hsize ?_ ?_ ?_ ?_
    · rw [hv 12#5, hv 13#5, hg .x24]; exact hst.utf8
    · rw [hg .x22]; exact hst.inString
    · rw [hg .x2]; exact hst.x2
    · rw [hg .x19]; exact hst.x19
  · rw [h18, hg .x18]; exact hst.x18

/-! ## Tail phase: optional padded tail block, then finish -/

/-- From `.Ltail_check` with every full block processed: process the space-padded tail block
    if `64 ∤ size`, then return. -/
theorem stage1_tail_phase_spec (base lut out spv x18v buf : BitVec 64) (s : State)
    (input : ByteArray) (cap : Nat) (arr : Nat → BitVec 32) (scratch : List (BitVec 8))
    (c : CalleeSaved)
    (hcap : input.size + 8 ≤ cap) (hsize : input.size < 2 ^ 32)
    (halign : spv &&& 0xf#64 = 0#64) (hscr : scratch.length = 64)
    (hpc : s.pc = base + Stage1Labels.tail_check) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * (input.size / 64)))
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 (input.size % 64))
    (hst : LoopState input lut out spv x18v (input.size / 64) arr s) :
    SepWP (stage1WordsProgram base) c.x30 s
      (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        bytesAt spv scratch ∗ frameSlots spv c)
      (FinalPost input buf lut out spv x18v cap c) := by
  by_cases hrem : input.size % 64 = 0
  · have hnb := numBlocks_of_dvd input hrem
    have hst' : LoopState input lut out spv x18v (numBlocks input) arr s := by
      rw [hnb]; exact hst
    have hfin := stage1_finish_spec base lut out spv x18v s
      (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        bytesAt spv scratch) input arr c hpc hrun (by rw [hx26, hrem]) hst' halign hsize
    have e : (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        bytesAt spv scratch ∗ frameSlots spv c) =
        (frameSlots spv c ∗ (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗
          u32Buf out cap arr ∗ bytesAt spv scratch)) := by ac_rfl
    rw [e]
    refine SepWP.mono hfin ?_
    rintro sf Pf _ _ ⟨⟨h0, hsp, h18, hrest⟩, hent⟩
    rw [← e] at hent
    exact ⟨arr, scratch, hent, h0, written_eq_indices input arr hst'.written, hsp, h18, hrest⟩
  · have hnb := numBlocks_of_not_dvd input hrem
    have hc : (stage1Blocks input (input.size / 64 + 1)).1.length + 8 ≤ cap := by
      have := stage1Blocks_length_le input (input.size / 64 + 1) (by rw [hnb]; exact Nat.le_refl _)
      omega
    have ht := stage1_tail_iter_spec base lut out spv x18v buf s (frameSlots spv c) input
      (input.size / 64) cap (input.size % 64) arr scratch hpc hrun hx0 (by omega) (by omega)
      (by omega) (by omega) hx26 hst halign hscr hc
    have e : (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        bytesAt spv scratch ∗ frameSlots spv c) =
        (bytesAt buf (inputBytes input) ∗ bytesAt spv scratch ∗ stage1LutMem lut ∗
          u32Buf out cap arr ∗ frameSlots spv c) := by ac_rfl
    rw [e]
    refine SepWP.seq ht ?_
    rintro sm Pm hpcm hrunm ⟨arr', scratch', hscr', hent, hstm, hx26m⟩
    refine SepWP.weaken_pre hent ?_
    have hstm' : LoopState input lut out spv x18v (numBlocks input) arr' sm := by
      rw [hnb]; exact hstm
    have hfin := stage1_finish_spec base lut out spv x18v sm
      (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗
        bytesAt spv scratch') input arr' c hpcm hrunm hx26m hstm' halign hsize
    have e' : (bytesAt buf (inputBytes input) ∗ bytesAt spv scratch' ∗ stage1LutMem lut ∗
          u32Buf out cap arr' ∗ frameSlots spv c) =
        (frameSlots spv c ∗ (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗
          u32Buf out cap arr' ∗ bytesAt spv scratch')) := by ac_rfl
    rw [e']
    refine SepWP.mono hfin ?_
    rintro sf Pf _ _ ⟨⟨h0, hsp, h18, hrest⟩, hentf⟩
    have e'' : (frameSlots spv c ∗ (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗
          u32Buf out cap arr' ∗ bytesAt spv scratch')) =
        (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗
          bytesAt spv scratch' ∗ frameSlots spv c) := by ac_rfl
    rw [e''] at hentf
    exact ⟨arr', scratch', hentf, h0, written_eq_indices input arr' hstm'.written, hsp, h18,
      hrest⟩

/-! ## Entry state is the loop invariant at `n = 0` -/

theorem loopState_of_entry {s sf : State} {spi buf len out lut : BitVec 64}
    (input : ByteArray) (arr : Nat → BitVec 32) (h : EntryState s sf spi buf len out lut) :
    LoopState input lut out (spi - 224#64) (s.readReg64 .x18) 0 arr sf := by
  refine ⟨h.consts, h.sp, h.x18, h.x19, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.x21]; rfl
  · rw [h.x22]; rfl
  · rw [h.x23]; rfl
  · rw [h.x2]
    show out = out + BitVec.ofNat 64 (4 * 0)
    simp
  · intro j hj
    exact absurd hj (Nat.not_lt_zero j)
  · rw [h.v14]
  · rw [h.v15]
  · rw [h.v12, h.v13, h.x24]
    exact utf8Inv_init

/-! ## Whole-function theorem -/

/-- **Correctness of `_simdjson_stage1_lut`.** Called per the C ABI with `x0 = buf`,
    `x1 = input.size`, `x2 = out`, `x3 = lut`, on an input of fewer than `2^32` bytes that does
    not wrap the address space, with an output buffer of at least `input.size + 8` `uint32_t`s,
    the 24,576-byte lookup table at `lut`, and a 16-byte-aligned stack with 224 free bytes below
    `sp`, the machine code returns to the caller's `x30` in a state satisfying `FinalPost`:
    `x0 = stage1Ret input`, the output buffer starts with exactly the reference structural
    indices, `sp` / `x18` / callee-saved registers are restored, and the input and the lookup
    table are unchanged. -/
theorem stage1_correct (base : BitVec 64) (s : State) (input : ByteArray)
    (spi buf out lut : BitVec 64) (cap : Nat) (arr : Nat → BitVec 32)
    (scratch : List (BitVec 8)) (old : CalleeSaved)
    (hpc : s.pc = base) (hrun : s.status = .Running)
    (hsp : s.sp = spi) (halign : spi &&& 0xf#64 = 0#64)
    (hx0 : s.readReg64 .x0 = buf) (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 input.size)
    (hx2 : s.readReg64 .x2 = out) (hx3 : s.readReg64 .x3 = lut)
    (hsize : input.size < 2 ^ 32) (hwrap : buf.toNat + input.size < 2 ^ 64)
    (hcap : input.size + 8 ≤ cap) (hscr : scratch.length = 64) :
    SepWP (stage1WordsProgram base) (s.readReg64 .x30) s
      (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        bytesAt (spi - 224#64) scratch ∗ frameSlots (spi - 224#64) old)
      (FinalPost input buf lut out (spi - 224#64) (s.readReg64 .x18) cap
        (CalleeSaved.ofState s)) := by
  have hN64 : input.size < 2 ^ 64 := by omega
  have halign' : (spi - 224#64) &&& 0xf#64 = 0#64 := by bv_decide
  have hentry := stage1_entry_spec base s spi buf (BitVec.ofNat 64 input.size) out lut scratch
    old (by rw [hpc]; simp) hrun hsp halign hx0 hx1 hx2 hx3
  have hult : buf.ult (buf + BitVec.ofNat 64 (64 * (input.size / 64))) =
      decide (0 < input.size / 64) := by
    have := ult_block_ptr buf 0 (input.size / 64) (by omega) (Nat.zero_le _)
    simpa using this
  rw [and_not63 input.size hN64, hult] at hentry
  have hentry' := SepWP.frame_sepPost hentry
    (F := bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr)
  have epre : (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        bytesAt (spi - 224#64) scratch ∗ frameSlots (spi - 224#64) old) =
      ((bytesAt (spi - 224#64) scratch ∗ frameSlots (spi - 224#64) old) ∗
        (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr)) := by ac_rfl
  rw [epre]
  have emid : ((bytesAt (spi - 224#64) scratch ∗
          frameSlots (spi - 224#64) (CalleeSaved.ofState s)) ∗
        (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr)) =
      (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        (bytesAt (spi - 224#64) scratch ∗
          frameSlots (spi - 224#64) (CalleeSaved.ofState s))) := by ac_rfl
  by_cases hN : 0 < input.size / 64
  · simp only [hN, decide_true, ↓reduceIte] at hentry'
    refine SepWP.seq hentry' ?_
    rintro sm Pm hpcm hrunm ⟨hE, hent⟩
    refine SepWP.weaken_pre hent ?_
    have hst0 := loopState_of_entry input arr hE
    have hx1m : sm.readReg64 .x1 = buf + BitVec.ofNat 64 (64 * (input.size / 64)) := by
      rw [hE.x1, and_not63 input.size hN64]
    have hx0m : sm.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * 0) := by
      rw [hE.x0]; simp
    have hloop := stage1_full_loop_spec base lut out (spi - 224#64) (s.readReg64 .x18) buf
      (bytesAt (spi - 224#64) scratch ∗ frameSlots (spi - 224#64) (CalleeSaved.ofState s))
      input cap hcap hwrap (input.size / 64 - 1) 0 sm arr (by omega) hpcm hrunm hx0m hx1m hst0
    rw [emid]
    refine SepWP.seq hloop ?_
    rintro sl Pl hpcl hrunl ⟨arr1, hentl, hstl, hx0l, hx26l⟩
    refine SepWP.weaken_pre hentl ?_
    have hx26 : sl.readReg64 .x26 = BitVec.ofNat 64 (input.size % 64) := by
      rw [hx26l, hE.x26, and_63]
    exact stage1_tail_phase_spec base lut out (spi - 224#64) (s.readReg64 .x18) buf sl input cap
      arr1 scratch (CalleeSaved.ofState s) hcap hsize halign' hscr hpcl hrunl hx0l hx26 hstl
  · simp only [hN, decide_false, Bool.false_eq_true, ↓reduceIte] at hentry'
    have hN0 : input.size / 64 = 0 := by omega
    refine SepWP.seq hentry' ?_
    rintro sm Pm hpcm hrunm ⟨hE, hent⟩
    refine SepWP.weaken_pre hent ?_
    have hst0 : LoopState input lut out (spi - 224#64) (s.readReg64 .x18) (input.size / 64) arr
        sm := by
      rw [hN0]; exact loopState_of_entry input arr hE
    have hx0m : sm.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * (input.size / 64)) := by
      rw [hE.x0, hN0]; simp
    have hx26 : sm.readReg64 .x26 = BitVec.ofNat 64 (input.size % 64) := by
      rw [hE.x26, and_63]
    rw [emid]
    exact stage1_tail_phase_spec base lut out (spi - 224#64) (s.readReg64 .x18) buf sm input cap
      arr scratch (CalleeSaved.ofState s) hcap hsize halign' hscr hpcm hrunm hx0m hx26 hst0

end SimdJson.Proofs.Stage1Main
