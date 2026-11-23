import SimdJson.Proofs.Stage1Math

/-!
# Whole-Buffer Composition of the 64-Byte Block Step

Pure (machine-independent) composition layer between the per-block theorems in
`SimdJson.Proofs.Stage1Math` and the top-level loop invariant of `_simdjson_stage1_lut`:

* `stage1Blocks input n` is the model of `n` iterations of the main loop: it threads the
  `Stage1State` through `stage1BlockStep` on space-padded 64-byte blocks and appends the
  flattened indices `64 * k + bit` of each block mask.
* `stage1IndexGlobal_eq_blocks` shows that running it for `numBlocks input` iterations
  (all full blocks plus one space-padded tail block when `64 ∤ input.size`) yields exactly
  the byte-by-byte reference `stage1IndexGlobal input`.
-/

namespace SimdJson.Proofs.Stage1Compose

open SimdJson.Spec SimdJson.Proofs.Stage1Math

/-! ## Position-indexed view of the byte-by-byte scanner -/

/-- Scanner state after consuming bytes `g 0, …, g (n - 1)` starting from `st0`. -/
def stateAt (g : Nat → UInt8) (st0 : Stage1State) : Nat → Stage1State
  | 0 => st0
  | n + 1 => (stage1StepGlobal (stateAt g st0 n) (g n)).2

/-- Whether the scanner emits an index at position `n`. -/
def emitAt (g : Nat → UInt8) (st0 : Stage1State) (n : Nat) : Bool :=
  (stage1StepGlobal (stateAt g st0 n) (g n)).1

/-- One iteration of the reference loop body as a pure function. -/
private def loopStep (g : Nat → UInt8) (s : Stage1State × Array Nat) (i : Nat) :
    Stage1State × Array Nat :=
  ((stage1StepGlobal s.1 (g i)).2, if (stage1StepGlobal s.1 (g i)).1 then s.2.push i else s.2)

private theorem foldl_loopStep (g : Nat → UInt8) (st0 : Stage1State) (n : Nat) :
    (List.range n).foldl (loopStep g) (st0, #[]) =
      (stateAt g st0 n, ((List.range n).filter (emitAt g st0)).toArray) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.filter_append]
    simp only [List.foldl_cons, List.foldl_nil, loopStep, stateAt, emitAt, List.filter_cons,
      List.filter_nil]
    by_cases h : (stage1StepGlobal (stateAt g st0 n) (g n)).1 = true <;> simp [h]

/-- The reference indexer is the position-indexed scan of its input. -/
theorem stage1IndexGlobal_eq_scan (input : ByteArray) :
    stage1IndexGlobal input =
      { indices := ((List.range input.size).filter (emitAt input.get! {})).toArray,
        unclosedString := (stateAt input.get! {} input.size).inString } := by
  unfold stage1IndexGlobal
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hbody : ∀ (i : Nat) (s : Stage1State × Array Nat),
      (if (stage1StepGlobal s.fst (input.get! i)).fst = true then
          (pure (ForInStep.yield ((stage1StepGlobal s.fst (input.get! i)).snd, s.snd.push i)) :
            Id (ForInStep (Stage1State × Array Nat)))
        else pure (ForInStep.yield ((stage1StepGlobal s.fst (input.get! i)).snd, s.snd))) =
      pure (ForInStep.yield (loopStep input.get! s i)) := by
    intro i s
    simp only [loopStep]
    split <;> rfl
  simp only [hbody, List.forIn_pure_yield_eq_foldl]
  have hn : (input.size - 0 + 1 - 1) / 1 = input.size := by omega
  rw [hn, ← List.range_eq_range']
  have he : (fun (b : Stage1State × Array Nat) (a : Nat) => loopStep input.get! b a) =
      loopStep input.get! := rfl
  rw [he, foldl_loopStep input.get! {} input.size]
  rfl

/-! ## Shifting and congruence -/

theorem stateAt_add (g : Nat → UInt8) (st0 : Stage1State) (a k : Nat) :
    stateAt g st0 (a + k) = stateAt (fun j => g (a + j)) (stateAt g st0 a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show stateAt g st0 ((a + k) + 1) = _
    simp only [stateAt, ih]

theorem emitAt_add (g : Nat → UInt8) (st0 : Stage1State) (a k : Nat) :
    emitAt g st0 (a + k) = emitAt (fun j => g (a + j)) (stateAt g st0 a) k := by
  simp only [emitAt, stateAt_add]

theorem stateAt_congr {g g' : Nat → UInt8} (st0 : Stage1State) (n : Nat)
    (h : ∀ j, j < n → g j = g' j) : stateAt g st0 n = stateAt g' st0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stateAt]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

theorem emitAt_congr {g g' : Nat → UInt8} (st0 : Stage1State) (n : Nat)
    (h : ∀ j, j ≤ n → g j = g' j) : emitAt g st0 n = emitAt g' st0 n := by
  simp only [emitAt]
  rw [stateAt_congr st0 n (fun j hj => h j (by omega)), h n (Nat.le_refl n)]

/-! ## One 64-byte block -/

/-- Extension of a 64-byte block to a `Nat`-indexed byte stream. -/
def blockFn (bytes : Fin 64 → UInt8) (j : Nat) : UInt8 :=
  if h : j < 64 then bytes ⟨j, h⟩ else 0x20

private theorem stage1BlockPrefix_succ (bytes : Fin 64 → UInt8) (st0 : Stage1State)
    (k : Nat) (hk : k + 1 ≤ 64) :
    stage1BlockPrefix bytes st0 (k + 1) hk =
      (if (stage1StepGlobal (stage1BlockPrefix bytes st0 k (by omega)).2 (bytes ⟨k, hk⟩)).1
        then (stage1BlockPrefix bytes st0 k (by omega)).1 ||| (1#64 <<< k)
        else (stage1BlockPrefix bytes st0 k (by omega)).1,
       (stage1StepGlobal (stage1BlockPrefix bytes st0 k (by omega)).2 (bytes ⟨k, hk⟩)).2) := rfl

private theorem stage1BlockPrefix_spec (bytes : Fin 64 → UInt8) (st0 : Stage1State)
    (k : Nat) (hk : k ≤ 64) :
    (stage1BlockPrefix bytes st0 k hk).2 = stateAt (blockFn bytes) st0 k ∧
    ∀ j, j < 64 → (stage1BlockPrefix bytes st0 k hk).1.getLsbD j =
      (decide (j < k) && emitAt (blockFn bytes) st0 j) := by
  induction k with
  | zero => exact ⟨rfl, fun j _ => by simp [stage1BlockPrefix]⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hb : blockFn bytes k = bytes ⟨k, hk⟩ := by
      have hk' : k < 64 := hk
      simp [blockFn, hk']
    rw [stage1BlockPrefix_succ, ih1, ← hb]
    refine ⟨rfl, fun j hj => ?_⟩
    have he : (stage1StepGlobal (stateAt (blockFn bytes) st0 k) (blockFn bytes k)).1 =
        emitAt (blockFn bytes) st0 k := rfl
    have hM := ih2 j hj
    dsimp only
    rw [he]
    by_cases hE : emitAt (blockFn bytes) st0 k = true
    · simp only [hE, ↓reduceIte]
      rw [BitVec.getLsbD_or, hM, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
      rcases Nat.lt_trichotomy j k with h | h | h
      · have h1 : j < k + 1 := by omega
        simp [h, h1]
      · subst h
        simp [hE, hj]
      · have h1 : ¬ j < k + 1 := by omega
        have h2 : ¬ j < k := by omega
        have h3 : ¬ j - k = 0 := by omega
        simp [h1, h2, h3]
    · simp only [hE, Bool.false_eq_true, ↓reduceIte]
      rw [hM]
      rcases Nat.lt_trichotomy j k with h | h | h
      · have h1 : j < k + 1 := by omega
        simp [h, h1]
      · subst h
        simp [hE]
      · have h1 : ¬ j < k + 1 := by omega
        have h2 : ¬ j < k := by omega
        simp [h1, h2]

private theorem stage1BlockStep_eq_prefix (bytes : Fin 64 → UInt8) (st0 : Stage1State) :
    stage1BlockStep bytes st0 = stage1BlockPrefix bytes st0 64 (Nat.le_refl 64) := by
  unfold stage1BlockStep
  suffices ∀ (k : Nat) (hk : k ≤ 64),
      ((List.finRange 64).take k).foldl
        (fun (acc : BitVec 64 × Stage1State) (i : Fin 64) =>
          let (emit, st') := stage1StepGlobal acc.2 (bytes i)
          let mask' := if emit then acc.1 ||| (1#64 <<< i.val) else acc.1
          (mask', st'))
        (0#64, st0) = stage1BlockPrefix bytes st0 k hk by
    have h64 : (List.finRange 64).take 64 = List.finRange 64 :=
      List.take_of_length_le (by simp)
    simpa [h64] using this 64 (Nat.le_refl 64)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have htake : (List.finRange 64).take (k + 1) =
        (List.finRange 64).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.foldl_append, ih (by omega)]
    rfl

/-- `stage1BlockStep` is 64 steps of the scanner: its mask has exactly the emitting positions
    set, and its state is the scanner state after the block. -/
theorem stage1BlockStep_spec (bytes : Fin 64 → UInt8) (st0 : Stage1State) :
    (stage1BlockStep bytes st0).2 = stateAt (blockFn bytes) st0 64 ∧
    bitsOfU64 (stage1BlockStep bytes st0).1 =
      (List.range 64).filter (emitAt (blockFn bytes) st0) := by
  rw [stage1BlockStep_eq_prefix]
  obtain ⟨h1, h2⟩ := stage1BlockPrefix_spec bytes st0 64 (Nat.le_refl 64)
  refine ⟨h1, ?_⟩
  unfold bitsOfU64
  apply List.filter_congr
  intro j hj
  rw [List.mem_range] at hj
  rw [h2 j hj]
  simp [hj]

/-! ## The block loop -/

/-- Input byte `j`, reading as an ASCII space past the end of the buffer (the tail block of
    `_simdjson_stage1_lut` is space-padded to 64 bytes on the stack). -/
def paddedGet (input : ByteArray) (j : Nat) : UInt8 :=
  if j < input.size then input.get! j else 0x20

/-- The `k`-th space-padded 64-byte block of `input`. -/
def blockBytes (input : ByteArray) (k : Nat) (i : Fin 64) : UInt8 :=
  paddedGet input (64 * k + i.val)

/-- Number of loop iterations: every full block, plus one padded tail block if
    `64 ∤ input.size`. -/
def numBlocks (input : ByteArray) : Nat := (input.size + 63) / 64

/-- Model of `n` iterations of the main loop: the indices emitted so far (each block mask
    flattened to `64 * k + bit`, ascending) and the carried scanner state. -/
def stage1Blocks (input : ByteArray) : Nat → List Nat × Stage1State
  | 0 => ([], {})
  | n + 1 =>
    ((stage1Blocks input n).1 ++
        (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).map
          (64 * n + ·),
      (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2)

theorem stage1Blocks_eq_scan (input : ByteArray) (n : Nat) :
    stage1Blocks input n =
      ((List.range (64 * n)).filter (emitAt (paddedGet input) {}),
        stateAt (paddedGet input) {} (64 * n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ :=
      stage1BlockStep_spec (blockBytes input n) (stateAt (paddedGet input) {} (64 * n))
    have hfn : ∀ j, j < 64 →
        blockFn (blockBytes input n) j = paddedGet input (64 * n + j) := by
      intro j hj
      simp [blockFn, blockBytes, hj]
    have hsucc : stage1Blocks input (n + 1) =
        ((stage1Blocks input n).1 ++
            (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).map
              (64 * n + ·),
          (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2) := rfl
    rw [hsucc, ih]
    dsimp only
    have hfilt :
        List.filter (emitAt (blockFn (blockBytes input n)) (stateAt (paddedGet input) {} (64 * n)))
            (List.range 64) =
          List.filter (emitAt (paddedGet input) {} ∘ fun x => 64 * n + x) (List.range 64) := by
      apply List.filter_congr
      intro j hj
      rw [List.mem_range] at hj
      simp only [Function.comp_apply, emitAt_add]
      exact emitAt_congr _ _ (fun i hi => hfn i (by omega))
    have hst :
        stateAt (blockFn (blockBytes input n)) (stateAt (paddedGet input) {} (64 * n)) 64 =
          stateAt (fun j => paddedGet input (64 * n + j)) (stateAt (paddedGet input) {} (64 * n))
            64 :=
      stateAt_congr _ _ hfn
    rw [h1, h2, show 64 * (n + 1) = 64 * n + 64 by omega, List.range_add, List.filter_append,
      List.filter_map, stateAt_add, hfilt, hst]

/-! ## Space padding of the tail block -/

theorem stateAt_padded_inString (input : ByteArray) (m : Nat) (hm : input.size ≤ m) :
    (stateAt (paddedGet input) {} m).inString =
      (stateAt input.get! {} input.size).inString := by
  induction m with
  | zero =>
    have h0 : input.size = 0 := by omega
    rw [h0]; rfl
  | succ m ih =>
    rcases Nat.lt_or_ge m input.size with hlt | hge
    · have heq : input.size = m + 1 := by omega
      rw [heq]
      congr 1
      apply stateAt_congr
      intro j hj
      have : j < input.size := by omega
      simp [paddedGet, this]
    · have hpad : paddedGet input m = 0x20 := by
        have : ¬ m < input.size := by omega
        simp [paddedGet, this]
      simp only [stateAt, hpad]
      rw [(stage1StepGlobal_space _).2, ih hge]

theorem filter_emitAt_padded (input : ByteArray) (m : Nat) (hm : input.size ≤ m) :
    (List.range m).filter (emitAt (paddedGet input) {}) =
      (List.range input.size).filter (emitAt input.get! {}) := by
  induction m with
  | zero =>
    have h0 : input.size = 0 := by omega
    simp [h0]
  | succ m ih =>
    rcases Nat.lt_or_ge m input.size with hlt | hge
    · have heq : input.size = m + 1 := by omega
      rw [heq]
      apply List.filter_congr
      intro j hj
      rw [List.mem_range] at hj
      apply emitAt_congr
      intro i hi
      have : i < input.size := by omega
      simp [paddedGet, this]
    · have hpad : paddedGet input m = 0x20 := by
        have : ¬ m < input.size := by omega
        simp [paddedGet, this]
      have hemit : emitAt (paddedGet input) {} m = false := by
        simp only [emitAt, hpad]
        exact (stage1StepGlobal_space _).1
      rw [List.range_succ, List.filter_append, ih hge]
      simp [hemit]

/-! ## Main composition theorem -/

/-- Running the block loop for `numBlocks input` iterations on the space-padded input yields
    exactly the byte-by-byte reference `stage1IndexGlobal input`: the same indices in the same
    order, and the same unclosed-string flag. -/
theorem stage1IndexGlobal_eq_blocks (input : ByteArray) :
    stage1IndexGlobal input =
      { indices := (stage1Blocks input (numBlocks input)).1.toArray,
        unclosedString := (stage1Blocks input (numBlocks input)).2.inString } := by
  have hm : input.size ≤ 64 * numBlocks input := by
    unfold numBlocks
    omega
  rw [stage1IndexGlobal_eq_scan, stage1Blocks_eq_scan, filter_emitAt_padded _ _ hm,
    stateAt_padded_inString _ _ hm]

end SimdJson.Proofs.Stage1Compose
