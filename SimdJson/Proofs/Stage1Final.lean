import SimdJson.Proofs.Stage1LoopDefs

/-!
# Pure Facts for Composing the 3-Mode Ring-Buffered Loop

Machine-independent lemmas used by the composition proofs of `_simdjson_stage1_lut`:

* the bytes consumed after `numBlocks input` blocks are the input followed by spaces, and their
  UTF-8 verdict is `isValidUtf8 input`;
* the emitted-index count is monotone and bounded by `input.size` (output-capacity side
  conditions of every flatten site);
* `LoopState.advance` / `DrainState.advance`: the loop and drain invariants step from block `n`
  to `n + 1` (resp. drain step `k` to `k + 1`) given register-level facts about the new state;
* the output array after the drain holds `(stage1IndexGlobal input).indices`.
-/

namespace SimdJson.Proofs.Stage1Final

open Arm64 SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Utf8State SimdJson.Proofs.Stage1Ring

/-! ## The consumed bytes -/

theorem blocksList_succ (input : ByteArray) (n : Nat) :
    blocksList input (n + 1) = blocksList input n ++ List.ofFn (blockBytes input n) := rfl

theorem blocksList_length (input : ByteArray) (n : Nat) :
    (blocksList input n).length = 64 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blocksList_succ, List.length_append, ih, List.length_ofFn]
    omega

/-- The first `n` blocks are the first `64 * n` bytes of the space-padded input. -/
theorem blocksList_eq_map (input : ByteArray) (n : Nat) :
    blocksList input n = (List.range (64 * n)).map (paddedGet input) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hblk : List.ofFn (blockBytes input n) =
        ((List.range 64).map (64 * n + ·)).map (paddedGet input) := by
      apply List.ext_getElem
      · rw [List.length_ofFn, List.length_map, List.length_map, List.length_range]
      · intro i h1 h2
        rw [List.getElem_ofFn, List.getElem_map, List.getElem_map, List.getElem_range]
        rfl
    rw [blocksList_succ, ih, hblk, show 64 * (n + 1) = 64 * n + 64 by omega, List.range_add,
      List.map_append]

theorem le_numBlocks (input : ByteArray) : input.size ≤ 64 * numBlocks input := by
  unfold numBlocks
  omega

theorem blocksList_numBlocks (input : ByteArray) :
    blocksList input (numBlocks input) =
      input.data.toList ++ List.replicate (64 * numBlocks input - input.size) (0x20 : UInt8) := by
  have hm := le_numBlocks input
  have hsz : input.data.toList.length = input.size := by
    rw [Array.length_toList]
    rfl
  rw [blocksList_eq_map]
  apply List.ext_getElem
  · rw [List.length_map, List.length_range, List.length_append, List.length_replicate, hsz]
    omega
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range]
    by_cases hi : i < input.size
    · rw [List.getElem_append_left (by omega)]
      simp [paddedGet, hi, ByteArray.get!]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      simp [paddedGet, hi]

theorem klRun_blocksList (input : ByteArray) :
    klRun (blocksList input (numBlocks input)) = isValidUtf8 input := by
  rw [blocksList_numBlocks, klRun_append_spaces, klRun_iff_isValidUtf8]

/-! ## The emitted indices -/

theorem stage1Blocks_length_succ (input : ByteArray) (n : Nat) :
    (stage1Blocks input (n + 1)).1.length =
      (stage1Blocks input n).1.length +
        (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).length := by
  have hsucc : stage1Blocks input (n + 1) =
      ((stage1Blocks input n).1 ++
          (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).map
            (64 * n + ·),
        (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2) := rfl
  rw [hsucc, List.length_append, List.length_map]

/-- The number of indices emitted is monotone in the number of blocks processed. -/
theorem stage1Blocks_length_mono (input : ByteArray) {n m : Nat} (h : n ≤ m) :
    (stage1Blocks input n).1.length ≤ (stage1Blocks input m).1.length := by
  rw [stage1Blocks_eq_scan, stage1Blocks_eq_scan]
  dsimp only
  rw [show 64 * m = 64 * n + (64 * m - 64 * n) by omega, List.range_add, List.filter_append,
    List.length_append]
  omega

theorem stage1Blocks_length_le (input : ByteArray) (n : Nat) (hn : n ≤ numBlocks input) :
    (stage1Blocks input n).1.length ≤ input.size := by
  refine Nat.le_trans (stage1Blocks_length_mono input hn) ?_
  rw [stage1Blocks_eq_scan]
  dsimp only
  rw [filter_emitAt_padded _ _ (le_numBlocks input)]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem stage1Blocks_final (input : ByteArray) :
    (stage1Blocks input (numBlocks input)).1 = (stage1IndexGlobal input).indices.toList ∧
    (stage1Blocks input (numBlocks input)).2.inString =
      (stage1IndexGlobal input).unclosedString := by
  rw [stage1IndexGlobal_eq_blocks]
  exact ⟨rfl, rfl⟩

/-! ## One block of the model -/

theorem stage1Blocks_succ (input : ByteArray) (n : Nat) :
    stage1Blocks input (n + 1) =
      ((stage1Blocks input n).1 ++
          (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).map
            (64 * n + ·),
        (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2) := rfl

theorem stage1Blocks_succ_state (input : ByteArray) (n : Nat) :
    (stage1Blocks input (n + 1)).2 =
      (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2 := by
  rw [stage1Blocks_succ]

theorem blockMask_eq (input : ByteArray) (n : Nat) :
    blockMask input n = (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1 := rfl

theorem modeAt_succ (input : ByteArray) (n : Nat) :
    modeAt input (n + 1) = nextMode (modeAt input n) (blockBytes input n) := rfl

/-- A block without backslashes, entered unescaped, leaves the scanner unescaped. -/
theorem stage1BlockStep_escaped_of_nobs (bytes : Fin 64 → UInt8) (st0 : Stage1State)
    (hesc : st0.escaped = false) (hnobs : hasBackslash bytes = false) :
    (stage1BlockStep bytes st0).2.escaped = false := by
  rw [← stage1BlockMath2Mask_eq_stage1BlockStep bytes st0 hesc
    ((hasBackslash_eq_false_iff bytes).mp hnobs)]
  simp only [stage1BlockMath2Mask]

theorem stage1Blocks_escaped_of_nobs (input : ByteArray) (n : Nat)
    (hesc : (stage1Blocks input n).2.escaped = false)
    (hnobs : hasBackslash (blockBytes input n) = false) :
    (stage1Blocks input (n + 1)).2.escaped = false := by
  rw [stage1Blocks_succ_state]
  exact stage1BlockStep_escaped_of_nobs _ _ hesc hnobs

/-! ## Output capacity of a flatten step -/

/-- Capacity side condition of the flatten that pops `ringMask input m`: valid for every ring
    position `m ≤ numBlocks input + 3` (main loop: `m < numBlocks`; drain: `m = numBlocks + k`,
    `k < 4`). -/
theorem flatten_cap (input : ByteArray) (cap m : Nat) (hcap : input.size + 8 ≤ cap)
    (hm : m ≤ numBlocks input + 3) :
    (stage1Blocks input (m - 4)).1.length + (bitsOfU64 (ringMask input m)).length + 8 ≤ cap := by
  rw [← ringMask_flatten_length]
  have := stage1Blocks_length_le input (m + 1 - 4) (by omega)
  omega

/-! ## The mode-independent part of the loop invariant -/

/-- `LoopState` without its mode-specific clause: what every mid-iteration chain carries. -/
structure CoreState (input : ByteArray) (lut out bmap spv x18v thresh : BitVec 64) (n : Nat)
    (arr : Nat → BitVec 32) (bm : Nat → BitVec 64) (r : Fin 4 → BitVec 64) (s : State) : Prop where
  consts : CommonConsts lut s
  sp  : s.sp = spv
  x18 : s.readReg64 .x18 = x18v
  threshLo : 2 ≤ thresh.toNat
  threshHi : thresh.toNat ≤ 64
  escaped : s.readReg64 .x21 = encEsc (stage1Blocks input n).2.escaped
  inString : s.readReg64 .x22 = encInStr (stage1Blocks input n).2.inString
  prevWasScalar : s.readReg64 .x23 = encScalar (stage1Blocks input n).2.prevWasScalar
  ring : RingState input n r (s.readReg64 .x16)
  x2  : s.readReg64 .x2 = out + BitVec.ofNat 64 (4 * (stage1Blocks input (n - 4)).1.length)
  written : ∀ j (hj : j < (stage1Blocks input (n - 4)).1.length),
      arr j = BitVec.ofNat 32 ((stage1Blocks input (n - 4)).1[j])
  bmapWritten : ∀ b, b < n → bm b = blockBsMask (blockBytes input b)

theorem _root_.SimdJson.Proofs.Stage1Loop.LoopState.core {m : Mode} {input : ByteArray}
    {lut out bmap spv x18v thresh : BitVec 64} {n : Nat}
    {arr : Nat → BitVec 32} {bm : Nat → BitVec 64} {r : Fin 4 → BitVec 64} {s : State}
    (h : LoopState m input lut out bmap spv x18v thresh n arr bm r s) :
    CoreState input lut out bmap spv x18v thresh n arr bm r s :=
  ⟨h.consts, h.sp, h.x18, h.threshLo, h.threshHi, h.escaped, h.inString, h.prevWasScalar, h.ring,
    h.x2, h.written, h.bmapWritten⟩

theorem CoreState.toLoopState {m : Mode} {input : ByteArray}
    {lut out bmap spv x18v thresh : BitVec 64} {n : Nat}
    {arr : Nat → BitVec 32} {bm : Nat → BitVec 64} {r : Fin 4 → BitVec 64} {s : State}
    (h : CoreState input lut out bmap spv x18v thresh n arr bm r s)
    (hm : ModeInv m input bmap n thresh s) :
    LoopState m input lut out bmap spv x18v thresh n arr bm r s :=
  ⟨h.consts, h.sp, h.x18, h.threshLo, h.threshHi, h.escaped, h.inString, h.prevWasScalar, h.ring,
    h.x2, h.written, h.bmapWritten, hm⟩

/-- `CoreState` advances from block `n` to `n + 1` once the new state `sf` has: the constants,
    the carried scanner state of `stage1BlockStep`, the ring index advanced, the popped mask
    `mask = r[n % 4]` flattened at `baseIdxOf n` into `arr'`, and `bm'` updated at index `n`
    with `blockBsMask (blockBytes input n)`. -/
theorem CoreState.advance {input : ByteArray} {lut out bmap spv x18v thresh thresh' : BitVec 64}
    {n : Nat} {arr arr' : Nat → BitVec 32} {bm bm' : Nat → BitVec 64}
    {r : Fin 4 → BitVec 64} {s sf : State} {mask : BitVec 64}
    (h : CoreState input lut out bmap spv x18v thresh n arr bm r s)
    (hmask : mask = r ⟨n % 4, by omega⟩)
    (hconsts : CommonConsts lut sf) (hsp : sf.sp = spv)
    (hx18 : sf.readReg64 .x18 = x18v)
    (hthLo : 2 ≤ thresh'.toNat) (hthHi : thresh'.toNat ≤ 64)
    (hx21 : sf.readReg64 .x21 =
      encEsc (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.escaped)
    (hx22 : sf.readReg64 .x22 =
      encInStr (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.inString)
    (hx23 : sf.readReg64 .x23 =
      encScalar (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.prevWasScalar)
    (hx16 : sf.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + 1) % 4)))
    (hx2 : sf.readReg64 .x2 = out + BitVec.ofNat 64
      (4 * ((stage1Blocks input (n - 4)).1.length + (bitsOfU64 mask).length)))
    (hkeep : ∀ i, i < (stage1Blocks input (n - 4)).1.length → arr' i = arr i)
    (hemit : ∀ j (hj : j < (bitsOfU64 mask).length),
      arr' ((stage1Blocks input (n - 4)).1.length + j) =
        baseIdxOf n + BitVec.ofNat 32 ((bitsOfU64 mask)[j]))
    (hbm : ∀ b, b < n + 1 → bm' b = blockBsMask (blockBytes input b)) :
    CoreState input lut out bmap spv x18v thresh' (n + 1) arr' bm'
      (ringSet r ⟨n % 4, by omega⟩
        (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1) sf := by
  have hm : mask = ringMask input n := hmask.trans h.ring.peek
  subst hm
  have hring := h.ring.push
  rw [← blockMask_eq]
  refine ⟨hconsts, hsp, hx18, hthLo, hthHi, ?_, ?_, ?_, ⟨hx16, hring.slots⟩, ?_, ?_, hbm⟩
  · rw [stage1Blocks_succ_state]; exact hx21
  · rw [stage1Blocks_succ_state]; exact hx22
  · rw [stage1Blocks_succ_state]; exact hx23
  · rw [hx2, ← ringMask_flatten_length]
  · exact ringMask_flatten_written input n arr arr' h.written hkeep hemit

/-! ## Stepping the loop invariant -/

theorem _root_.SimdJson.Proofs.Stage1Loop.LoopState.advance {m m' : Mode} {input : ByteArray}
    {lut out bmap spv x18v thresh thresh' : BitVec 64}
    {n : Nat} {arr arr' : Nat → BitVec 32} {bm bm' : Nat → BitVec 64}
    {r : Fin 4 → BitVec 64} {s sf : State} {mask : BitVec 64}
    (h : LoopState m input lut out bmap spv x18v thresh n arr bm r s)
    (hmask : mask = r ⟨n % 4, by omega⟩)
    (hconsts : CommonConsts lut sf) (hsp : sf.sp = spv)
    (hx18 : sf.readReg64 .x18 = x18v)
    (hthLo : 2 ≤ thresh'.toNat) (hthHi : thresh'.toNat ≤ 64)
    (hx21 : sf.readReg64 .x21 =
      encEsc (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.escaped)
    (hx22 : sf.readReg64 .x22 =
      encInStr (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.inString)
    (hx23 : sf.readReg64 .x23 =
      encScalar (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2.prevWasScalar)
    (hx16 : sf.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + 1) % 4)))
    (hx2 : sf.readReg64 .x2 = out + BitVec.ofNat 64
      (4 * ((stage1Blocks input (n - 4)).1.length + (bitsOfU64 mask).length)))
    (hkeep : ∀ i, i < (stage1Blocks input (n - 4)).1.length → arr' i = arr i)
    (hemit : ∀ j (hj : j < (bitsOfU64 mask).length),
      arr' ((stage1Blocks input (n - 4)).1.length + j) =
        baseIdxOf n + BitVec.ofNat 32 ((bitsOfU64 mask)[j]))
    (hbm : ∀ b, b < n + 1 → bm' b = blockBsMask (blockBytes input b))
    (hmode : ModeInv m' input bmap (n + 1) thresh' sf) :
    LoopState m' input lut out bmap spv x18v thresh' (n + 1) arr' bm'
      (ringSet r ⟨n % 4, by omega⟩
        (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1) sf :=
  (h.core.advance hmask hconsts hsp hx18 hthLo hthHi hx21 hx22 hx23 hx16 hx2 hkeep hemit hbm).toLoopState hmode

/-- The drain invariant advances from drain step `k` to `k + 1` (`k < 4`) once the new state
    `sf` has the popped mask `mask = r[(n + k) % 4]` flattened at `baseIdxOf (n + k)` into
    `arr'`, `x16`, `v14`, `v15` advanced, and the registers read by `.Lfinish` untouched. -/
theorem _root_.SimdJson.Proofs.Stage1Loop.DrainState.advance {input : ByteArray}
    {lut out spv x18v : BitVec 64} {n k : Nat} {arr arr' : Nat → BitVec 32}
    {r : Fin 4 → BitVec 64} {s sf : State} {mask : BitVec 64}
    (h : DrainState input lut out spv x18v n k arr r s) (hk : k < 4)
    (hmask : mask = r ⟨(n + k) % 4, by omega⟩)
    (hsp : sf.sp = spv) (hx18 : sf.readReg64 .x18 = x18v)
    (hx28 : sf.readReg64 .x28 = lut)
    (hx22 : sf.readReg64 .x22 = s.readReg64 .x22) (hx24 : sf.readReg64 .x24 = s.readReg64 .x24)
    (hv12 : sf.readVReg128 12#5 = s.readVReg128 12#5)
    (hv13 : sf.readVReg128 13#5 = s.readVReg128 13#5)
    (hx16 : sf.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + k + 1) % 4)))
    (hv14 : sf.readVReg128 14#5 = splat32 (baseIdxOf (n + k + 1)))
    (hv15 : sf.readVReg128 15#5 = splat32 (baseIdxOf (n + k + 1) + 32#32))
    (hx2 : sf.readReg64 .x2 = out + BitVec.ofNat 64
      (4 * ((stage1Blocks input (n + k - 4)).1.length + (bitsOfU64 mask).length)))
    (hkeep : ∀ i, i < (stage1Blocks input (n + k - 4)).1.length → arr' i = arr i)
    (hemit : ∀ j (hj : j < (bitsOfU64 mask).length),
      arr' ((stage1Blocks input (n + k - 4)).1.length + j) =
        baseIdxOf (n + k) + BitVec.ofNat 32 ((bitsOfU64 mask)[j])) :
    DrainState input lut out spv x18v n (k + 1) arr' r sf := by
  have hm : mask = ringMask input (n + k) := hmask.trans (h.slots ⟨k, hk⟩)
  subst hm
  refine ⟨hsp, hx18, hx28, by rw [hx22]; exact h.inString, ?_, hx16, h.slots, hv14, hv15,
    ?_, ?_⟩
  · rw [hv12, hv13, hx24]; exact h.utf8
  · rw [hx2, ← ringMask_flatten_length]; rfl
  · exact ringMask_flatten_written input (n + k) arr arr' h.written hkeep hemit

/-- After the fourth drain step every block has been flattened. -/
theorem _root_.SimdJson.Proofs.Stage1Loop.DrainState.written_final {input : ByteArray}
    {lut out spv x18v : BitVec 64} {n : Nat} {arr : Nat → BitVec 32}
    {r : Fin 4 → BitVec 64} {s : State}
    (h : DrainState input lut out spv x18v n 4 arr r s) :
    ∀ j (hj : j < (stage1Blocks input n).1.length),
      arr j = BitVec.ofNat 32 ((stage1Blocks input n).1[j]) := by
  have := h.written
  simpa using this

/-! ## Backslash bitmap and `firstBsUpTo` lemmas -/

theorem bmapWritten_step {input : ByteArray} {n : Nat} {bm : Nat → BitVec 64}
    (hprev : ∀ b, b < n → bm b = blockBsMask (blockBytes input b))
    {v : BitVec 64} (hv : v = blockBsMask (blockBytes input n)) :
    ∀ b, b < n + 1 → u64Set bm n v b = blockBsMask (blockBytes input b) := by
  intro b hb
  unfold u64Set
  by_cases hbn : b = n
  · subst hbn; simp [hv]
  · simp [hbn, hprev b (by omega)]

theorem blockBsMask_blockBytes_eq_bsBitmapWord (input : ByteArray) (b : Nat) :
    blockBsMask (blockBytes input b) = bsBitmapWord input b := by
  unfold bsBitmapWord blockBytes paddedGet
  rfl

theorem firstBsUpTo_eq_neg1_or_lt (input : ByteArray) (n : Nat) :
    firstBsUpTo input n = (-1 : BitVec 64) ∨
    ∃ b, b < n ∧ firstBsUpTo input n = BitVec.ofNat 64 (64 * b) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    unfold firstBsUpTo
    rcases ih with hneg | ⟨b, hlt, hb⟩
    · rw [hneg, ite_eq_left rfl]
      by_cases hbs : hasBackslash (blockBytes input n) = true
      · rw [ite_eq_left hbs]; exact Or.inr ⟨n, by omega, rfl⟩
      · rw [ite_eq_right hbs]; exact Or.inl rfl
    · by_cases hneg : firstBsUpTo input n = (-1 : BitVec 64)
      · rw [ite_eq_left hneg]
        by_cases hbs : hasBackslash (blockBytes input n) = true
        · rw [ite_eq_left hbs]; exact Or.inr ⟨n, by omega, rfl⟩
        · rw [ite_eq_right hbs]; exact Or.inl rfl
      · rw [ite_eq_right hneg]
        exact Or.inr ⟨b, by omega, hb⟩

theorem firstBsUpTo_succ_of_nobs (input : ByteArray) (n : Nat)
    (hnobs : hasBackslash (blockBytes input n) = false) :
    firstBsUpTo input (n + 1) = firstBsUpTo input n := by
  change (if firstBsUpTo input n = (-1 : BitVec 64) then
    if hasBackslash (blockBytes input n) then BitVec.ofNat 64 (64 * n) else (-1 : BitVec 64)
    else firstBsUpTo input n) = firstBsUpTo input n
  rw [hnobs]
  split <;> simp_all

theorem firstBsUpTo_succ_of_ne_neg1 (input : ByteArray) (n : Nat)
    (hne : firstBsUpTo input n ≠ (-1 : BitVec 64)) :
    firstBsUpTo input (n + 1) = firstBsUpTo input n := by
  change (if firstBsUpTo input n = (-1 : BitVec 64) then
    if hasBackslash (blockBytes input n) then BitVec.ofNat 64 (64 * n) else (-1 : BitVec 64)
    else firstBsUpTo input n) = firstBsUpTo input n
  exact ite_eq_right hne

/-- Unsigned `min(firstBsUpTo input n, 64 * n)` equals `firstBsUpTo input (n + 1)` whenever
    block `n` has a backslash and `64 * n < 2^31`. -/
theorem firstBsUpTo_min_of_bs (input : ByteArray) (n : Nat)
    (hbs : hasBackslash (blockBytes input n) = true) (hbound : 64 * n < 2 ^ 31) :
    (if (firstBsUpTo input n).ult (BitVec.ofNat 64 (64 * n)) then firstBsUpTo input n
      else BitVec.ofNat 64 (64 * n)) = firstBsUpTo input (n + 1) := by
  rcases firstBsUpTo_eq_neg1_or_lt input n with hneg | ⟨b, hlt, hb⟩
  · have hult : ((-1 : BitVec 64).ult (BitVec.ofNat 64 (64 * n))) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * n < 2 ^ 64)]
      have hm1 : (-1 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      rw [hm1]
      exact decide_eq_false (by omega)
    change _ = (if firstBsUpTo input n = (-1 : BitVec 64) then
      if hasBackslash (blockBytes input n) then BitVec.ofNat 64 (64 * n) else (-1 : BitVec 64)
      else firstBsUpTo input n)
    rw [hneg, hult, ite_eq_left rfl, ite_eq_left hbs]
    rfl
  · have hne : firstBsUpTo input n ≠ (-1 : BitVec 64) := by
      rw [hb]
      intro hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * b < 2 ^ 64)] at this
      have hm1 : (-1 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      omega
    rw [firstBsUpTo_succ_of_ne_neg1 input n hne, hb]
    have hult : (BitVec.ofNat 64 (64 * b)).ult (BitVec.ofNat 64 (64 * n)) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 64 * b < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 64 * n < 2 ^ 64)]
      exact decide_eq_true (by omega)
    rw [hult]
    rfl

theorem firstBsUpTo_succ_ne_neg1_of_bs (input : ByteArray) (n : Nat)
    (hbs : hasBackslash (blockBytes input n) = true) (hbound : 64 * n < 2 ^ 31) :
    firstBsUpTo input (n + 1) ≠ (-1 : BitVec 64) := by
  simp only [firstBsUpTo, hbs, ↓reduceIte]
  split
  · intro hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * n < 2 ^ 64)] at this
    have hm1 : (-1 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
    omega
  · assumption

/-- `firstBsUpTo input n = -1` iff no byte in the first `n` blocks is `'\\'`. -/
theorem firstBsUpTo_eq_neg1_iff (input : ByteArray) (n : Nat) (hbound : 64 * n < 2 ^ 31) :
    firstBsUpTo input n = (-1 : BitVec 64) ↔
      ∀ b, b < n → hasBackslash (blockBytes input b) = false := by
  induction n with
  | zero => simp [firstBsUpTo]
  | succ n ih =>
    have ih' := ih (by omega)
    constructor
    · intro h b hb
      by_cases hbn : b = n
      · subst hbn
        cases hbs : hasBackslash (blockBytes input b) with
        | false => rfl
        | true => exact absurd h (firstBsUpTo_succ_ne_neg1_of_bs input b hbs (by omega))
      · have hprev : firstBsUpTo input n = (-1 : BitVec 64) := by
          by_cases he : firstBsUpTo input n = (-1 : BitVec 64)
          · exact he
          · rw [firstBsUpTo_succ_of_ne_neg1 input n he] at h
            exact absurd h he
        exact ih'.mp hprev b (by omega)
    · intro hall
      have hprev : firstBsUpTo input n = (-1 : BitVec 64) := ih'.mpr (fun b hb => hall b (by omega))
      rw [firstBsUpTo_succ_of_nobs input n (hall n (by omega)), hprev]

private theorem hasBackslash_blockBytes_iff (input : ByteArray) (b : Nat) :
    hasBackslash (blockBytes input b) = true ↔
      ∃ j : Fin 64, 64 * b + j.val < input.size ∧ input.get! (64 * b + j.val) = 0x5c := by
  rw [show hasBackslash (blockBytes input b) = true ↔ ¬ hasBackslash (blockBytes input b) = false
    by cases hasBackslash (blockBytes input b) <;> simp]
  rw [hasBackslash_eq_false_iff]
  constructor
  · intro h
    exact Classical.byContradiction fun hne => h fun j heq => by
      unfold blockBytes paddedGet at heq
      by_cases hlt : 64 * b + j.val < input.size
      · simp only [hlt, ↓reduceIte] at heq
        exact hne ⟨j, hlt, heq⟩
      · simp only [hlt, ↓reduceIte] at heq
        exact absurd heq (by decide)
  · rintro ⟨j, hlt, heq⟩ hall
    have hneq := hall j
    unfold blockBytes paddedGet at hneq
    simp only [hlt, ↓reduceIte] at hneq
    exact hneq heq

theorem firstBsUpTo_numBlocks (input : ByteArray) (hsize : input.size < 2 ^ 31) :
    firstBsUpTo input (numBlocks input) = firstBsBlockOffset input := by
  unfold firstBsBlockOffset
  have hnb : 64 * numBlocks input ≤ input.size + 63 := by unfold numBlocks; omega
  have hle := le_numBlocks input
  cases hfind : (List.range input.size).find? (fun i => input.get! i == 0x5c) with
  | none =>
    have hnone : ∀ i, i < input.size → input.get! i ≠ 0x5c := by
      intro i hi heq
      have h1 := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
      simp [heq] at h1
    have hneg : firstBsUpTo input (numBlocks input) = (-1 : BitVec 64) := by
      have haux : ∀ k, k ≤ numBlocks input → firstBsUpTo input k = (-1 : BitVec 64) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [firstBsUpTo_succ_of_nobs input k, ih (by omega)]
          rw [hasBackslash_eq_false_iff]
          intro j
          unfold blockBytes paddedGet
          by_cases hlt : 64 * k + j.val < input.size
          · simp only [hlt, ↓reduceIte]
            exact hnone (64 * k + j.val) hlt
          · simp only [hlt, ↓reduceIte]
            decide
      exact haux (numBlocks input) (Nat.le_refl _)
    rw [hneg]; rfl
  | some i =>
    have hi_mem : i ∈ List.range input.size := List.mem_of_find?_eq_some hfind
    have hi_lt : i < input.size := List.mem_range.mp hi_mem
    have hi_bs : input.get! i = 0x5c := eq_of_beq (List.find?_some (p := fun i => input.get! i == 0x5c) hfind)
    have hbefore : ∀ j, j < i → input.get! j ≠ 0x5c := by
      intro j hj heq
      have hidx := List.find?_eq_some_iff_getElem.mp hfind
      obtain ⟨_, k, hk, hget, hmin⟩ := hidx
      rw [List.getElem_range] at hget
      have := hmin j (by omega)
      rw [List.getElem_range] at this
      simp [heq] at this
    have hb_lt : i / 64 < numBlocks input := by unfold numBlocks; omega
    have hbs : hasBackslash (blockBytes input (i / 64)) = true := by
      rw [hasBackslash_blockBytes_iff]
      refine ⟨⟨i % 64, by omega⟩, by dsimp only; omega, ?_⟩
      simpa [show 64 * (i / 64) + i % 64 = i by omega] using hi_bs
    have hpre : ∀ b', b' < i / 64 → hasBackslash (blockBytes input b') = false := by
      intro b' hb'
      rw [hasBackslash_eq_false_iff]
      intro j
      unfold blockBytes paddedGet
      have hlt : 64 * b' + j.val < i := by omega
      have hlt' : 64 * b' + j.val < input.size := by omega
      simp only [hlt', ↓reduceIte]
      exact hbefore (64 * b' + j.val) hlt
    have haux : ∀ k, i / 64 < k → k ≤ numBlocks input →
        firstBsUpTo input k = BitVec.ofNat 64 (64 * (i / 64)) := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases heq : i / 64 = k
        · rw [← heq]
          have hneg : firstBsUpTo input (i / 64) = (-1 : BitVec 64) :=
            (firstBsUpTo_eq_neg1_iff input (i / 64) (by omega)).mpr hpre
          simp [firstBsUpTo, hneg, hbs]
        · have ih' := ih (by omega) (by omega)
          have hne : firstBsUpTo input k ≠ (-1 : BitVec 64) := by
            rw [ih']
            intro hc
            have := congrArg BitVec.toNat hc
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 64 * (i / 64) < 2 ^ 64)] at this
            have hm1 : (-1 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
            omega
          rw [firstBsUpTo_succ_of_ne_neg1 input k hne, ih']
    exact haux (numBlocks input) hb_lt (Nat.le_refl _)

/-! ## Mode 2 signed `x26` arithmetic (`x26 = 64 * n - 256` as signed `BitVec 64`) -/

private theorem toInt_ofInt32_in_range (x : Int) (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; unfold Int.bmod; dsimp only; omega

private theorem toInt_ofInt64_in_range (x : Int) (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (BitVec.ofInt 64 x).toInt = x := by
  rw [BitVec.toInt_ofInt]; unfold Int.bmod; dsimp only; omega

theorem baseIdxOf_signExtend_eq (n : Nat) (h : 64 * n < 2 ^ 31) :
    (baseIdxOf n).signExtend 64 = BitVec.ofInt 64 (64 * (n : Int) - 256) := by
  unfold baseIdxOf
  have h1 : (BitVec.ofNat 32 (64 * n) - 256#32) = BitVec.ofInt 32 (64 * (n : Int) - 256) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  rw [h1]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega),
      toInt_ofInt32_in_range _ (by omega) (by omega),
      toInt_ofInt64_in_range _ (by omega) (by omega)]

theorem mode2_x26_truncate_eq (n : Nat) :
    (BitVec.ofInt 64 (64 * (n : Int) - 256)).truncate 32 = baseIdxOf n := by
  unfold baseIdxOf
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_sub,
    BitVec.toNat_ofNat]
  omega

theorem mode2_x26_add64 (n : Nat) :
    BitVec.ofInt 64 (64 * (n : Int) - 256) + 64#64 =
      BitVec.ofInt 64 (64 * ((n + 1 : Nat) : Int) - 256) := by
  rw [show (64#64 : BitVec 64) = BitVec.ofInt 64 64 from rfl, ← BitVec.ofInt_add]
  congr 1; push_cast; omega

theorem mode2_x26_asr3_add32 (bmap : BitVec 64) (n : Nat) (h : 64 * n ≤ 2 ^ 31) :
    bmap + (BitVec.ofInt 64 (64 * (n : Int) - 256)).sshiftRight 3 + 32#64 =
      bmap + BitVec.ofNat 64 (8 * n) := by
  have hshift : (BitVec.ofInt 64 (64 * (n : Int) - 256)).sshiftRight 3 + 32#64 =
      BitVec.ofNat 64 (8 * n) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_add, BitVec.toInt_sshiftRight,
        toInt_ofInt64_in_range _ (by omega) (by omega)]
    have h32 : (32#64 : BitVec 64).toInt = 32 := by decide
    have hbn : (BitVec.ofNat 64 (8 * n)).toInt = (8 * n : Int) := by
      rw [show BitVec.ofNat 64 (8 * n) = BitVec.ofInt 64 (8 * (n : Int)) from by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofInt]; omega]
      exact toInt_ofInt64_in_range _ (by omega) (by omega)
    have hshr : (64 * (n : Int) - 256) >>> 3 = 8 * (n : Int) - 32 := by
      rw [Int.shiftRight_eq_div_pow]
      omega
    rw [h32, hbn, hshr]
    have hsum : 8 * (n : Int) - 32 + 32 = 8 * (n : Int) := by omega
    rw [hsum, ← BitVec.toInt_ofInt]
    exact toInt_ofInt64_in_range _ (by omega) (by omega)
  rw [BitVec.add_assoc, hshift]

theorem baseIdxOf_add256_zeroExtend (n : Nat) (h : 64 * n < 2 ^ 31) :
    (baseIdxOf n + 256#32).zeroExtend 64 = BitVec.ofNat 64 (64 * n) := by
  unfold baseIdxOf
  have hadd : BitVec.ofNat 32 (64 * n) - 256#32 + 256#32 = BitVec.ofNat 32 (64 * n) := by
    bv_omega
  rw [hadd]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem ofNat64_64mul_lsr3 (n : Nat) (h : 64 * n < 2 ^ 31) :
    BitVec.ofNat 64 (64 * n) >>> 3 = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  omega

/-! ## The output array -/

private theorem written_aux (arr : Nat → BitVec 32) (l : List Nat) (a : Array Nat)
    (ha : l = a.toList)
    (h : ∀ j (hj : j < l.length), arr j = BitVec.ofNat 32 (l[j])) :
    ∀ j (hj : j < a.size), arr j = BitVec.ofNat 32 (a[j]) := by
  subst ha
  intro j hj
  rw [h j (by rw [Array.length_toList]; exact hj), Array.getElem_toList]

theorem written_eq_indices (input : ByteArray) (arr : Nat → BitVec 32)
    (h : ∀ j (hj : j < (stage1Blocks input (numBlocks input)).1.length),
      arr j = BitVec.ofNat 32 ((stage1Blocks input (numBlocks input)).1[j])) :
    ∀ j (hj : j < (stage1IndexGlobal input).indices.size),
      arr j = BitVec.ofNat 32 ((stage1IndexGlobal input).indices[j]) :=
  written_aux arr _ _ (stage1Blocks_final input).1 h

end SimdJson.Proofs.Stage1Final
