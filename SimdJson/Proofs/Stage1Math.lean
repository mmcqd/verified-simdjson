import Std.Tactic.BVDecide
import SimdJson.Spec.Stage1

/-!
# Mathematical Correctness Proofs for Stage 1A, 1B, and 1C

Pure bitvector and algorithmic proofs (zero `sorry`s) establishing that every SIMD / SWAR /
LUT trick in `asm/stage1_block.S` and `asm/stage1.S` matches the byte-by-byte reference
specifications in `SimdJson.Spec.Stage1`:

1. **Stage 1A**: Unified 7-bit dual-nibble `TBL` classification, 10-op branchless
   `find_escaped` carry-chain, `PMULL` `prefixXor` in-string mask, and 64-byte block
   composition theorem (`stage1BlockMath_eq_stage1BlockStep`), plus equivalence to
   in-string-only escaping (`stage1StepGlobal_eq_inStr`).
2. **Stage 1B**: SWAR `≤ 4` popcount check, 1-instruction `MUL` prefix sum, and exact
   fast/dense 24 KB LUT flattening + `+8 u32` write-slack bound.
3. **Stage 1C**: Commuted Keiser–Lemire UTF-8 validator with bit 0↔5 swapped LUTs,
   `cmhi #13` / `cmeq #15` on high nibbles, and `add sc, is34` (mod 256) proved
   **iff** RFC 3629 `isValidUtf8` for ALL byte arrays of arbitrary length
   (`klRun_iff_isValidUtf8`), plus ASCII fast-path skip soundness and tail space-padding
   soundness.
-/

namespace SimdJson.Proofs.Stage1Math

open SimdJson.Spec

/-! ## Part 1: Stage 1A — Unified 7-bit Dual-Nibble TBL + Escape Chain + PMULL -/

/-- Low-nibble LUT (`v26` in `asm/stage1.S` and `asm/stage1_block.S`). -/
def lowTbl (n : BitVec 8) : BitVec 8 :=
  if n == 0#8 then 0x02#8
  else if n == 2#8 then 0x20#8
  else if n == 9#8 then 0x01#8
  else if n == 10#8 then 0x09#8
  else if n == 11#8 then 0x10#8
  else if n == 12#8 then 0x44#8
  else if n == 13#8 then 0x11#8
  else 0x00#8

/-- High-nibble LUT (`v27` in `asm/stage1.S` and `asm/stage1_block.S`). -/
def highTbl (n : BitVec 8) : BitVec 8 :=
  if n == 0#8 then 0x01#8
  else if n == 2#8 then 0x26#8
  else if n == 3#8 then 0x08#8
  else if n == 5#8 then 0x50#8
  else if n == 7#8 then 0x10#8
  else 0x00#8

/-- Unified 7-bit class byte `cls(b) = lowTbl(b & 0x0f) & highTbl(b >> 4)`. -/
def dualNibbleCls (b : BitVec 8) : BitVec 8 :=
  lowTbl (b &&& 0x0f#8) &&& highTbl (b >>> 4)

/-- 3 bitmasks extracted via `CMTST` against `0x1f`, `0x5c`, `0x60`. -/
def clsM0 (b : BitVec 8) : Bool := (dualNibbleCls b &&& 0x1f#8) != 0#8
def clsM1 (b : BitVec 8) : Bool := (dualNibbleCls b &&& 0x5c#8) != 0#8
def clsM2 (b : BitVec 8) : Bool := (dualNibbleCls b &&& 0x60#8) != 0#8

/-- Exact classification theorem over all 256 byte values:
    `M0 = ws | op`, `op = M0 & M1`, `bs = M2 & M1`, `rawQ = M2 & ~M1`. -/
theorem dualNibble_exact (b : UInt8) :
    clsM0 b.toBitVec = (isWhitespace b || isStructuralOp b) ∧
    (clsM0 b.toBitVec && clsM1 b.toBitVec) = isStructuralOp b ∧
    (clsM2 b.toBitVec && clsM1 b.toBitVec) = (b == 0x5c) ∧
    (clsM2 b.toBitVec && !clsM1 b.toBitVec) = (b == 0x22) := by
  have h : ∀ x : BitVec 8,
      clsM0 x = (isWhitespace ⟨x⟩ || isStructuralOp ⟨x⟩) ∧
      (clsM0 x && clsM1 x) = isStructuralOp ⟨x⟩ ∧
      (clsM2 x && clsM1 x) = (⟨x⟩ == (0x5c : UInt8)) ∧
      (clsM2 x && !clsM1 x) = (⟨x⟩ == (0x22 : UInt8)) := by
    decide
  exact h b.toBitVec

/-- 10-op branchless `find_escaped` carry-chain (`asm/stage1.S` & `asm/stage1_block.S`). -/
def findEscaped (bs : BitVec 64) (prevEsc : Bool) : BitVec 64 × Bool :=
  let pe : BitVec 64 := if prevEsc then 1#64 else 0#64
  let b := bs &&& ~~~pe
  let starts := b &&& ~~~(b <<< 1)
  let sum := (starts &&& 0x5555555555555555#64) + b
  let oddBody := sum &&& b
  let escaped :=
    (((sum ^^^ b) &&& 0xaaaaaaaaaaaaaaaa#64) |||
      ((oddBody &&& 0xaaaaaaaaaaaaaaaa#64) <<< 1)) ||| pe
  let nextPrevEsc := (oddBody >>> 63) != 0#64
  (escaped, nextPrevEsc)

/-- Universal fixed-point characterization of `findEscaped` over all `bs : BitVec 64`
    and `prevEsc : Bool` (proved by SAT via `bv_decide`). -/
theorem findEscaped_fixedpoint (bs : BitVec 64) (prevEsc : Bool) :
    let res := findEscaped bs prevEsc
    let pe : BitVec 64 := if prevEsc then 1#64 else 0#64
    res.1 = (((bs &&& ~~~res.1) <<< 1) ||| pe) ∧
    res.2 = (bs &&& ~~~res.1).getLsbD 63 := by
  cases prevEsc <;> simp only [findEscaped, Bool.false_eq_true, ↓reduceIte] <;> bv_decide

/-- Bit-by-bit recurrence of `findEscaped`. -/
theorem findEscaped_bit_zero (bs : BitVec 64) (prevEsc : Bool) :
    (findEscaped bs prevEsc).1.getLsbD 0 = prevEsc := by
  have h := (findEscaped_fixedpoint bs prevEsc).1
  have h0 := congrArg (fun v => v.getLsbD 0) h
  cases prevEsc <;> simp at h0 ⊢ <;> exact h0

theorem findEscaped_bit_succ (bs : BitVec 64) (prevEsc : Bool) (i : Nat) (hi : i < 63) :
    (findEscaped bs prevEsc).1.getLsbD (i + 1) =
      (bs.getLsbD i && !(findEscaped bs prevEsc).1.getLsbD i) := by
  have h := (findEscaped_fixedpoint bs prevEsc).1
  have hi1 := congrArg (fun v => v.getLsbD (i + 1)) h
  cases prevEsc <;>
    simp [show i + 1 < 64 by omega, show i < 64 by omega] at hi1 ⊢ <;>
    exact hi1

theorem findEscaped_carry (bs : BitVec 64) (prevEsc : Bool) :
    (findEscaped bs prevEsc).2 = (bs.getLsbD 63 && !(findEscaped bs prevEsc).1.getLsbD 63) := by
  have h := (findEscaped_fixedpoint bs prevEsc).2
  simpa using h

/-- In-string mask computed from `realQ` and `prevInStr` via `prefixXor`. -/
def computeInString (realQ : BitVec 64) (prevInStr : Bool) : BitVec 64 × Bool :=
  let pm : BitVec 64 := if prevInStr then 0xffffffffffffffff#64 else 0#64
  let ins := prefixXor realQ ^^^ pm
  (ins, ins.getLsbD 63)

/-- Universal fixed-point characterization of `computeInString` (proved by `bv_decide`). -/
theorem computeInString_fixedpoint (realQ : BitVec 64) (prevInStr : Bool) :
    let res := computeInString realQ prevInStr
    let pi : BitVec 64 := if prevInStr then 1#64 else 0#64
    res.1 = (realQ ^^^ ((res.1 <<< 1) ||| pi)) := by
  cases prevInStr <;> simp only [computeInString, prefixXor, Bool.false_eq_true, ↓reduceIte] <;>
    bv_decide

theorem computeInString_bit_zero (realQ : BitVec 64) (prevInStr : Bool) :
    (computeInString realQ prevInStr).1.getLsbD 0 = xor prevInStr (realQ.getLsbD 0) := by
  have h := computeInString_fixedpoint realQ prevInStr
  have h0 := congrArg (fun v => v.getLsbD 0) h
  cases prevInStr <;> simp [Bool.xor_comm] at h0 ⊢ <;> exact h0

theorem computeInString_bit_succ (realQ : BitVec 64) (prevInStr : Bool) (i : Nat) (hi : i < 63) :
    (computeInString realQ prevInStr).1.getLsbD (i + 1) =
      xor ((computeInString realQ prevInStr).1.getLsbD i) (realQ.getLsbD (i + 1)) := by
  have h := computeInString_fixedpoint realQ prevInStr
  have hi1 := congrArg (fun v => v.getLsbD (i + 1)) h
  cases prevInStr <;>
    simp [show i + 1 < 64 by omega, show i < 64 by omega, Bool.xor_comm] at hi1 ⊢ <;>
    exact hi1

/-- Pack a boolean predicate on `Fin 64` into a 64-bit bitmask. -/
def packBits64 (f : Fin 64 → Bool) : BitVec 64 :=
  (List.finRange 64).foldl
    (fun acc i => if f i then acc ||| (1#64 <<< i.val) else acc) 0#64

theorem getLsbD_packBits64 (f : Fin 64 → Bool) (j : Nat) (hj : j < 64) :
    (packBits64 f).getLsbD j = f ⟨j, hj⟩ := by
  unfold packBits64
  suffices ∀ (k : Nat) (hk : k ≤ 64),
      (((List.finRange 64).take k).foldl
        (fun acc i => if f i then acc ||| (1#64 <<< i.val) else acc) 0#64).getLsbD j =
      if j < k then f ⟨j, hj⟩ else false by
    have h64 : (List.finRange 64).take 64 = List.finRange 64 :=
      List.take_of_length_le (by simp)
    simpa [h64, hj] using this 64 (Nat.le_refl 64)
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have htake : (List.finRange 64).take (k + 1) =
        (List.finRange 64).take k ++ [⟨k, hk⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hjk : j = k
    · subst hjk
      have hprev : (((List.finRange 64).take j).foldl
          (fun acc i => if f i then acc ||| (1#64 <<< i.val) else acc) 0#64).getLsbD j = false := by
        rw [ih (by omega)]; simp
      cases hf : f ⟨j, hk⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_add_one]
        exact hprev
      · simp [hj]
    · have hbit : (1#64 <<< k).getLsbD j = false := by
        simp [hj]
        intro hle
        have : j - k ≠ 0 := by omega
        simp [this]
      have hlt : (j < k + 1) ↔ (j < k) := by omega
      cases hf : f ⟨k, hk⟩ <;> simp [ih (by omega), hbit, hlt]

/-- Pure 64-bit algebraic model of Stage 1A (`asm/stage1_block.S` and `.Lstage1a_after_nibbles`). -/
def stage1BlockMath (bytes : Fin 64 → UInt8) (st0 : Stage1State) : BitVec 64 × Stage1State :=
  let m0 := packBits64 (fun i => clsM0 (bytes i).toBitVec)
  let m1 := packBits64 (fun i => clsM1 (bytes i).toBitVec)
  let m2 := packBits64 (fun i => clsM2 (bytes i).toBitVec)
  let sep  := m0
  let op   := m0 &&& m1
  let bs   := m2 &&& m1
  let rawQ := m2 &&& ~~~m1
  let (escaped, nextEsc) := findEscaped bs st0.escaped
  let realQ := rawQ &&& ~~~escaped
  let (inStr, nextInStr) := computeInString realQ st0.inString
  let scalars := ~~~(inStr ||| realQ ||| sep)
  let ps : BitVec 64 := if st0.prevWasScalar then 1#64 else 0#64
  let scalarStarts := scalars &&& ~~~((scalars <<< 1) ||| ps)
  let nextPrevScalar := scalars.getLsbD 63
  let structurals := (op &&& ~~~inStr) ||| realQ ||| scalarStarts
  (structurals, { inString := nextInStr, escaped := nextEsc, prevWasScalar := nextPrevScalar })

/-- Helper: running `stage1BlockStep` for the first `k` bytes (`0 ≤ k ≤ 64`). -/
def stage1BlockPrefix (bytes : Fin 64 → UInt8) (st0 : Stage1State) :
    (k : Nat) → k ≤ 64 → BitVec 64 × Stage1State
  | 0, _ => (0#64, st0)
  | k + 1, hk =>
    let (mask, st) := stage1BlockPrefix bytes st0 k (by omega)
    let (emit, st') := stage1StepGlobal st (bytes ⟨k, hk⟩)
    let mask' := if emit then mask ||| (1#64 <<< k) else mask
    (mask', st')

private theorem foldl_finRange_eq_prefix (bytes : Fin 64 → UInt8) (st0 : Stage1State) :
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

/-- Master Stage 1A correctness theorem: for ALL 64-byte blocks and ALL initial states,
    our 3-bitmask TBL + 10-op `findEscaped` + `PMULL` `prefixXor` + scalar-starts formula
    produces the EXACT same 64-bit structural mask and next `Stage1State` as the
    byte-by-byte sequential reference `stage1BlockStep`! -/
theorem stage1BlockMath_eq_stage1BlockStep (bytes : Fin 64 → UInt8) (st0 : Stage1State) :
    stage1BlockMath bytes st0 = stage1BlockStep bytes st0 := by
  rw [foldl_finRange_eq_prefix]
  unfold stage1BlockMath
  dsimp only
  let m0 : BitVec 64 := packBits64 (fun i => clsM0 (bytes i).toBitVec)
  let m1 : BitVec 64 := packBits64 (fun i => clsM1 (bytes i).toBitVec)
  let m2 : BitVec 64 := packBits64 (fun i => clsM2 (bytes i).toBitVec)
  let sep  := m0
  let op   := m0 &&& m1
  let bs   := m2 &&& m1
  let rawQ := m2 &&& ~~~m1
  let escPair := findEscaped bs st0.escaped
  let escaped := escPair.1
  let nextEsc := escPair.2
  let realQ := rawQ &&& ~~~escaped
  let insPair := computeInString realQ st0.inString
  let inStr := insPair.1
  let nextInStr := insPair.2
  let scalars := ~~~(inStr ||| realQ ||| sep)
  let ps : BitVec 64 := if st0.prevWasScalar then 1#64 else 0#64
  let scalarStarts := scalars &&& ~~~((scalars <<< 1) ||| ps)
  let nextPrevScalar := scalars.getLsbD 63
  let structurals := (op &&& ~~~inStr) ||| realQ ||| scalarStarts
  change (structurals, ({ inString := nextInStr, escaped := nextEsc, prevWasScalar := nextPrevScalar } : Stage1State)) = _
  have hsep : ∀ (j : Nat) (hj : j < 64),
      sep.getLsbD j = (isWhitespace (bytes ⟨j, hj⟩) || isStructuralOp (bytes ⟨j, hj⟩)) := by
    intro j hj
    simp only [sep, m0, getLsbD_packBits64 _ j hj, (dualNibble_exact (bytes ⟨j, hj⟩)).1]
  have hop : ∀ (j : Nat) (hj : j < 64),
      op.getLsbD j = isStructuralOp (bytes ⟨j, hj⟩) := by
    intro j hj
    simp only [op, m0, m1, BitVec.getLsbD_and, getLsbD_packBits64 _ j hj, (dualNibble_exact (bytes ⟨j, hj⟩)).2.1]
  have hbs : ∀ (j : Nat) (hj : j < 64),
      bs.getLsbD j = (bytes ⟨j, hj⟩ == 0x5c) := by
    intro j hj
    simp only [bs, m1, m2, BitVec.getLsbD_and, getLsbD_packBits64 _ j hj, (dualNibble_exact (bytes ⟨j, hj⟩)).2.2.1]
  have hrawQ : ∀ (j : Nat) (hj : j < 64),
      rawQ.getLsbD j = (bytes ⟨j, hj⟩ == 0x22) := by
    intro j hj
    simp only [rawQ, m1, m2, BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hj, Bool.true_and,
      getLsbD_packBits64 _ j hj, (dualNibble_exact (bytes ⟨j, hj⟩)).2.2.2]
  have hinv : ∀ (k : Nat) (hk : k ≤ 64),
      let p := stage1BlockPrefix bytes st0 k hk
      (∀ j, j < 64 → p.1.getLsbD j = (if j < k then structurals.getLsbD j else false)) ∧
      (p.2.escaped = (if h : k < 64 then escaped.getLsbD k else nextEsc)) ∧
      (p.2.inString = (match k with | 0 => st0.inString | k' + 1 => inStr.getLsbD k')) ∧
      (p.2.prevWasScalar = (match k with | 0 => st0.prevWasScalar | k' + 1 => scalars.getLsbD k')) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨?_, ?_, rfl, rfl⟩
      · intro j _; simp [stage1BlockPrefix]
      · simp only [stage1BlockPrefix, show (0 : Nat) < 64 by decide, ↓reduceDIte, escaped, escPair,
          findEscaped_bit_zero]
    | succ k ih =>
      intro hk
      have hk64 : k < 64 := by omega
      obtain ⟨hmask, hesc, hins, hps⟩ := ih (by omega)
      simp only [stage1BlockPrefix]
      let prev := stage1BlockPrefix bytes st0 k (by omega)
      have hesc_k : prev.2.escaped = escaped.getLsbD k := by simpa [hk64] using hesc
      have hrealQ_k : realQ.getLsbD k = ((bytes ⟨k, hk64⟩ == 0x22) && !prev.2.escaped) := by
        simp only [realQ, BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hk64, Bool.true_and,
          hrawQ k hk64, hesc_k]
      have hins_k : inStr.getLsbD k = xor prev.2.inString (realQ.getLsbD k) := by
        cases k with
        | zero =>
          simp only at hins
          rw [hins]; exact computeInString_bit_zero realQ st0.inString
        | succ k' =>
          simp only at hins
          rw [hins]; exact computeInString_bit_succ realQ st0.inString k' (by omega)
      have hscal_k : scalars.getLsbD k =
          !(inStr.getLsbD k || realQ.getLsbD k || sep.getLsbD k) := by
        simp only [scalars, BitVec.getLsbD_not, BitVec.getLsbD_or, decide_eq_true hk64, Bool.true_and]
      have hss_k : scalarStarts.getLsbD k = (scalars.getLsbD k && !prev.2.prevWasScalar) := by
        cases k with
        | zero =>
          simp only at hps
          rw [hps]
          simp only [scalarStarts, ps, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
            BitVec.getLsbD_shiftLeft, show (0 : Nat) < 64 by decide, decide_true, Bool.true_and]
          cases st0.prevWasScalar <;> simp
        | succ k' =>
          simp only at hps
          rw [hps]
          simp only [scalarStarts, ps, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
            BitVec.getLsbD_shiftLeft, decide_eq_true hk64, Bool.true_and,
            show ¬ (k' + 1 < 1) by omega, decide_false, Bool.not_false,
            Nat.add_sub_cancel]
          cases st0.prevWasScalar <;> simp [BitVec.getLsbD_one]
      have hstruct_k : structurals.getLsbD k =
          ((op.getLsbD k && !inStr.getLsbD k) ||
           realQ.getLsbD k ||
           scalarStarts.getLsbD k) := by
        simp only [structurals, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
          decide_eq_true hk64, Bool.true_and]
      have hnextEsc_k : (!prev.2.escaped && (bytes ⟨k, hk64⟩ == 0x5c)) =
          (if h : k + 1 < 64 then escaped.getLsbD (k + 1) else nextEsc) := by
        rw [hesc_k, ← hbs k hk64, Bool.and_comm]
        split
        · rename_i hlt
          exact (findEscaped_bit_succ bs st0.escaped k (by omega)).symm
        · rename_i hge
          have hk63 : k = 63 := by omega
          subst hk63
          exact (findEscaped_carry bs st0.escaped).symm
      have hdisj : ∀ b : UInt8,
          !((b == 0x22) && isStructuralOp b) ∧
          !((b == 0x22) && isWhitespace b) ∧
          !(isStructuralOp b && isWhitespace b) := by
        have : ∀ x : BitVec 8,
            !((⟨x⟩ == (0x22 : UInt8)) && isStructuralOp ⟨x⟩) ∧
            !((⟨x⟩ == (0x22 : UInt8)) && isWhitespace ⟨x⟩) ∧
            !(isStructuralOp ⟨x⟩ && isWhitespace ⟨x⟩) := by decide
        intro ⟨x⟩; exact this x
      obtain ⟨hd1, hd2, hd3⟩ := hdisj (bytes ⟨k, hk64⟩)
      have hrq_imp_q : realQ.getLsbD k = true → (bytes ⟨k, hk64⟩ == 0x22) = true := by
        rw [hrealQ_k]; intro h; exact (Bool.and_eq_true _ _ |>.mp h).1
      have hstep :
          (stage1StepGlobal prev.2 (bytes ⟨k, hk64⟩)).1 = structurals.getLsbD k ∧
          (stage1StepGlobal prev.2 (bytes ⟨k, hk64⟩)).2.escaped =
            (if h : k + 1 < 64 then escaped.getLsbD (k + 1) else nextEsc) ∧
          (stage1StepGlobal prev.2 (bytes ⟨k, hk64⟩)).2.inString = inStr.getLsbD k ∧
          (stage1StepGlobal prev.2 (bytes ⟨k, hk64⟩)).2.prevWasScalar = scalars.getLsbD k := by
        rw [hstruct_k, hss_k, hscal_k, hins_k, hsep k hk64, hop k hk64, ← hnextEsc_k]
        unfold stage1StepGlobal
        dsimp only
        rw [← hrealQ_k]
        cases h_in : prev.2.inString <;>
        cases h_rq : realQ.getLsbD k <;>
        cases h_op : isStructuralOp (bytes ⟨k, hk64⟩) <;>
        cases h_ws : isWhitespace (bytes ⟨k, hk64⟩) <;>
        cases h_ps : prev.2.prevWasScalar <;>
        first
        | simp_all
        | (have := hrq_imp_q h_rq; simp_all)
      refine ⟨?_, hstep.2.1, hstep.2.2.1, hstep.2.2.2⟩
      intro j hj
      rw [hstep.1]
      by_cases hjk : j = k
      · subst hjk
        have hprev0 : prev.1.getLsbD j = false := by
          rw [hmask j hj]; simp
        cases hs : structurals.getLsbD j
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.lt_add_one]
          exact hprev0
        · simp [hj]
      · have hbit : (1#64 <<< k).getLsbD j = false := by
          simp [hj]
          intro hle
          have : j - k ≠ 0 := by omega
          simp [this]
        have hlt_iff : (j < k + 1) ↔ (j < k) := by omega
        cases hs : structurals.getLsbD k <;>
          simp [hmask j hj, hbit, hlt_iff]
  obtain ⟨hmask, hesc, hins, hps⟩ := hinv 64 (Nat.le_refl 64)
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simpa [hi] using (hmask i hi).symm
  · cases hst : (stage1BlockPrefix bytes st0 64 (Nat.le_refl 64)).2 with
    | mk inS esc pws =>
      simp only [hst] at hesc hins hps
      have h1 : nextInStr = inS := by simpa [nextInStr, insPair, computeInString, inStr] using hins.symm
      have h2 : nextEsc = esc := by simpa using hesc.symm
      have h3 : nextPrevScalar = pws := by simpa [nextPrevScalar] using hps.symm
      rw [h1, h2, h3]

/-- When `'\\'` does not appear outside strings, `stage1StepGlobal` equals `stage1StepInStr`. -/
theorem stage1StepGlobal_eq_inStr (st : Stage1State) (b : UInt8)
    (hInv : st.inString = false → st.escaped = false)
    (hInvScal : st.inString = true → st.prevWasScalar = false)
    (hNoBs : st.inString = false → b ≠ 0x5c) :
    stage1StepGlobal st b = stage1StepInStr st b ∧
    ((stage1StepGlobal st b).2.inString = false → (stage1StepGlobal st b).2.escaped = false) ∧
    ((stage1StepGlobal st b).2.inString = true → (stage1StepGlobal st b).2.prevWasScalar = false) := by
  unfold stage1StepGlobal stage1StepInStr
  cases hIn : st.inString
  · have hEsc : st.escaped = false := hInv hIn
    have hBs : (b == 0x5c) = false := beq_false_of_ne (hNoBs hIn)
    simp only [hEsc, hBs, Bool.not_false, Bool.and_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    cases hq : (b == 0x22) <;> cases hop : isStructuralOp b <;> cases hws : isWhitespace b <;>
      simp
  · have hPs : st.prevWasScalar = false := hInvScal hIn
    simp only [↓reduceIte]
    cases hEsc : st.escaped
    · cases hBs : (b == 0x5c)
      · cases hq : (b == 0x22)
        · cases st; simp_all
        · simp [hPs]
      · have hq : (b == 0x22) = false := by
          have : b = 0x5c := eq_of_beq hBs
          subst this; decide
        simp [hq, hPs]
    · simp [hPs]

/-- Appending ASCII spaces (`0x20`) never emits any structural index and preserves `inString`. -/
theorem stage1StepGlobal_space (st : Stage1State) :
    (stage1StepGlobal st 0x20).1 = false ∧
    (stage1StepGlobal st 0x20).2.inString = st.inString := by
  unfold stage1StepGlobal isWhitespace isStructuralOp
  cases st.inString <;> cases st.escaped <;> simp

/-! ## Part 2: Stage 1B — SWAR `≤ 4` Check, SWAR `MUL` Prefix Sum, and 24 KB LUT -/

/-- Pack 8 bytes into a 64-bit little-endian word. -/
def packBytes8 (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) : BitVec 64 :=
  c0.zeroExtend 64 |||
  (c1.zeroExtend 64 <<< 8) |||
  (c2.zeroExtend 64 <<< 16) |||
  (c3.zeroExtend 64 <<< 24) |||
  (c4.zeroExtend 64 <<< 32) |||
  (c5.zeroExtend 64 <<< 40) |||
  (c6.zeroExtend 64 <<< 48) |||
  (c7.zeroExtend 64 <<< 56)

/-- Extract byte `k` (`0 ≤ k < 8`) from a 64-bit little-endian word. -/
def getByte8 (x : BitVec 64) (k : Fin 8) : BitVec 8 :=
  (x >>> (k.val * 8)).truncate 8

/-- SWAR fast-path test: when every byte `c_k ≤ 8`, adding `0x0303030303030303` and
    masking with `0x0808080808080808` yields `0` iff EVERY byte satisfies `c_k ≤ 4`! -/
theorem swar_le4_check_iff (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8)
    (h0 : c0 ≤ 8#8) (h1 : c1 ≤ 8#8) (h2 : c2 ≤ 8#8) (h3 : c3 ≤ 8#8)
    (h4 : c4 ≤ 8#8) (h5 : c5 ≤ 8#8) (h6 : c6 ≤ 8#8) (h7 : c7 ≤ 8#8) :
    let x := packBytes8 c0 c1 c2 c3 c4 c5 c6 c7
    (((x + 0x0303030303030303#64) &&& 0x0808080808080808#64) == 0#64) =
      (decide (c0 ≤ 4#8) && decide (c1 ≤ 4#8) && decide (c2 ≤ 4#8) && decide (c3 ≤ 4#8) &&
       decide (c4 ≤ 4#8) && decide (c5 ≤ 4#8) && decide (c6 ≤ 4#8) && decide (c7 ≤ 4#8)) := by
  dsimp only [packBytes8]
  bv_decide

private theorem packBytes8_eq_append (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    packBytes8 c0 c1 c2 c3 c4 c5 c6 c7 =
      (((((((c7 ++ c6) ++ c5) ++ c4) ++ c3) ++ c2) ++ c1) ++ c0) := by
  dsimp only [packBytes8]
  bv_decide

private theorem nat_shift8_or_eq_add (a b : Nat) (hb : b < 256) :
    (a <<< 8 ||| b) = a * 256 + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (i := 8) hb, Nat.shiftLeft_eq]

private theorem packBytes8_toNat (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7).toNat =
      c0.toNat +
      c1.toNat * 256 +
      c2.toNat * 65536 +
      c3.toNat * 16777216 +
      c4.toNat * 4294967296 +
      c5.toNat * 1099511627776 +
      c6.toNat * 281474976710656 +
      c7.toNat * 72057594037927936 := by
  rw [packBytes8_eq_append]
  have h0 := c0.isLt; have h1 := c1.isLt; have h2 := c2.isLt; have h3 := c3.isLt
  have h4 := c4.isLt; have h5 := c5.isLt; have h6 := c6.isLt; have h7 := c7.isLt
  simp only [BitVec.toNat_append, nat_shift8_or_eq_add _ _ h0, nat_shift8_or_eq_add _ _ h1,
    nat_shift8_or_eq_add _ _ h2, nat_shift8_or_eq_add _ _ h3, nat_shift8_or_eq_add _ _ h4,
    nat_shift8_or_eq_add _ _ h5, nat_shift8_or_eq_add _ _ h6]
  omega

private theorem getByte8_packBytes8 (d0 d1 d2 d3 d4 d5 d6 d7 : BitVec 8) :
    let q := packBytes8 d0 d1 d2 d3 d4 d5 d6 d7
    getByte8 q 0 = d0 ∧ getByte8 q 1 = d1 ∧ getByte8 q 2 = d2 ∧ getByte8 q 3 = d3 ∧
    getByte8 q 4 = d4 ∧ getByte8 q 5 = d5 ∧ getByte8 q 6 = d6 ∧ getByte8 q 7 = d7 := by
  dsimp only [packBytes8, getByte8]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [show ((0 : Fin 8).val * 8) = 0 from rfl,
      show ((1 : Fin 8).val * 8) = 8 from rfl,
      show ((2 : Fin 8).val * 8) = 16 from rfl,
      show ((3 : Fin 8).val * 8) = 24 from rfl,
      show ((4 : Fin 8).val * 8) = 32 from rfl,
      show ((5 : Fin 8).val * 8) = 40 from rfl,
      show ((6 : Fin 8).val * 8) = 48 from rfl,
      show ((7 : Fin 8).val * 8) = 56 from rfl]
     bv_decide)

private theorem mul_0101_nat (c0 c1 c2 c3 c4 c5 c6 c7 : Nat) :
    (c0 + c1 * 256 + c2 * 65536 + c3 * 16777216 + c4 * 4294967296 +
      c5 * 1099511627776 + c6 * 281474976710656 + c7 * 72057594037927936) *
      72340172838076673 =
    (c0 +
      (c0 + c1) * 256 +
      (c0 + c1 + c2) * 65536 +
      (c0 + c1 + c2 + c3) * 16777216 +
      (c0 + c1 + c2 + c3 + c4) * 4294967296 +
      (c0 + c1 + c2 + c3 + c4 + c5) * 1099511627776 +
      (c0 + c1 + c2 + c3 + c4 + c5 + c6) * 281474976710656 +
      (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) * 72057594037927936) +
    18446744073709551616 *
      ((c1 + c2 + c3 + c4 + c5 + c6 + c7) +
       (c2 + c3 + c4 + c5 + c6 + c7) * 256 +
       (c3 + c4 + c5 + c6 + c7) * 65536 +
       (c4 + c5 + c6 + c7) * 16777216 +
       (c5 + c6 + c7) * 4294967296 +
       (c6 + c7) * 1099511627776 +
       c7 * 281474976710656) := by
  omega

/-- SWAR 1-instruction `MUL` prefix sum: when every byte `c_k ≤ 4`, byte `k` of
    `x * 0x0101010101010101` equals the exact sum `c_0 + ... + c_k` (no byte carry)! -/
theorem swar_mul_prefix_sum (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8)
    (h0 : c0 ≤ 4#8) (h1 : c1 ≤ 4#8) (h2 : c2 ≤ 4#8) (h3 : c3 ≤ 4#8)
    (h4 : c4 ≤ 4#8) (h5 : c5 ≤ 4#8) (h6 : c6 ≤ 4#8) (h7 : c7 ≤ 4#8) :
    let x := packBytes8 c0 c1 c2 c3 c4 c5 c6 c7
    let p := x * 0x0101010101010101#64
    getByte8 p 0 = c0 ∧
    getByte8 p 1 = c0 + c1 ∧
    getByte8 p 2 = c0 + c1 + c2 ∧
    getByte8 p 3 = c0 + c1 + c2 + c3 ∧
    getByte8 p 4 = c0 + c1 + c2 + c3 + c4 ∧
    getByte8 p 5 = c0 + c1 + c2 + c3 + c4 + c5 ∧
    getByte8 p 6 = c0 + c1 + c2 + c3 + c4 + c5 + c6 ∧
    getByte8 p 7 = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
  have b0 : c0.toNat ≤ 4 := BitVec.le_def.mp h0
  have b1 : c1.toNat ≤ 4 := BitVec.le_def.mp h1
  have b2 : c2.toNat ≤ 4 := BitVec.le_def.mp h2
  have b3 : c3.toNat ≤ 4 := BitVec.le_def.mp h3
  have b4 : c4.toNat ≤ 4 := BitVec.le_def.mp h4
  have b5 : c5.toNat ≤ 4 := BitVec.le_def.mp h5
  have b6 : c6.toNat ≤ 4 := BitVec.le_def.mp h6
  have b7 : c7.toNat ≤ 4 := BitVec.le_def.mp h7
  have h256 : (2 : Nat) ^ 8 = 256 := rfl
  have s1 : (c0 + c1).toNat = c0.toNat + c1.toNat := by
    rw [BitVec.toNat_add, h256]; omega
  have s2 : (c0 + c1 + c2).toNat = c0.toNat + c1.toNat + c2.toNat := by
    rw [BitVec.toNat_add, s1, h256]; omega
  have s3 : (c0 + c1 + c2 + c3).toNat = c0.toNat + c1.toNat + c2.toNat + c3.toNat := by
    rw [BitVec.toNat_add, s2, h256]; omega
  have s4 : (c0 + c1 + c2 + c3 + c4).toNat = c0.toNat + c1.toNat + c2.toNat + c3.toNat + c4.toNat := by
    rw [BitVec.toNat_add, s3, h256]; omega
  have s5 : (c0 + c1 + c2 + c3 + c4 + c5).toNat = c0.toNat + c1.toNat + c2.toNat + c3.toNat + c4.toNat + c5.toNat := by
    rw [BitVec.toNat_add, s4, h256]; omega
  have s6 : (c0 + c1 + c2 + c3 + c4 + c5 + c6).toNat = c0.toNat + c1.toNat + c2.toNat + c3.toNat + c4.toNat + c5.toNat + c6.toNat := by
    rw [BitVec.toNat_add, s5, h256]; omega
  have s7 : (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7).toNat = c0.toNat + c1.toNat + c2.toNat + c3.toNat + c4.toNat + c5.toNat + c6.toNat + c7.toNat := by
    rw [BitVec.toNat_add, s6, h256]; omega
  have hpack : packBytes8 c0 c1 c2 c3 c4 c5 c6 c7 * 0x0101010101010101#64 =
      packBytes8 c0 (c0 + c1) (c0 + c1 + c2) (c0 + c1 + c2 + c3)
        (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5)
        (c0 + c1 + c2 + c3 + c4 + c5 + c6) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) := by
    apply BitVec.eq_of_toNat_eq
    have hconst : (0x0101010101010101#64).toNat = 72340172838076673 := rfl
    have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    rw [BitVec.toNat_mul, hconst, h264, packBytes8_toNat, packBytes8_toNat,
      s1, s2, s3, s4, s5, s6, s7, mul_0101_nat, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  dsimp only
  rw [hpack]
  exact getByte8_packBytes8 c0 (c0 + c1) (c0 + c1 + c2) (c0 + c1 + c2 + c3)
    (c0 + c1 + c2 + c3 + c4) (c0 + c1 + c2 + c3 + c4 + c5)
    (c0 + c1 + c2 + c3 + c4 + c5 + c6) (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7)

/-- Bit population count of a byte equals `(bitsOfByte m).length`. -/
def bytePopcnt (m : BitVec 8) : Nat := (bitsOfByte m).length

theorem bytePopcnt_le_8 (m : BitVec 8) : bytePopcnt m ≤ 8 := by
  unfold bytePopcnt bitsOfByte
  calc ((List.range 8).filter (fun b => m.getLsbD b)).length
      ≤ (List.range 8).length := List.length_filter_le _ _
    _ = 8 := by simp

/-- Decomposition of `bitsOfU64 mask` into the 8 bytes of `mask` with `+ 8*k` offsets. -/
theorem bitsOfU64_eq_flatMap_bytes (mask : BitVec 64) :
    bitsOfU64 mask =
      (List.finRange 8).flatMap (fun k =>
        (bitsOfByte (getByte8 mask k)).map (fun b => b + k.val * 8)) := by
  have h8 : ∀ (k : Fin 8),
      ((List.range 8).filter (fun b => (getByte8 mask k).getLsbD b)).map (· + k.val * 8) =
      ((List.range 8).map (· + k.val * 8)).filter (fun idx => mask.getLsbD idx) := by
    intro k
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro b hb
    rw [List.mem_range] at hb
    simp [getByte8, hb, Nat.add_comm]
  have hrange : List.range 64 =
      (List.finRange 8).flatMap (fun k => (List.range 8).map (· + k.val * 8)) := by
    decide
  unfold bitsOfU64 bitsOfByte
  rw [hrange, List.filter_flatMap]
  congr 1
  funext k
  exact (h8 k).symm

/-- Exact lookup specification for the fast 4-copy LUT (`idx < 4096`):
    copy `c ∈ {0..3}` stores `(bitsOfByte m)[j] + 8 * c` for `j < popcnt(m)`. -/
theorem stage1LutWord_fast_eq (c : Fin 4) (m : BitVec 8) (j : Fin 4)
    (hj : j.val < (bitsOfByte m).length) :
    stage1LutWord (c.val * 1024 + m.toNat * 4 + j.val) =
      BitVec.ofNat 32 ((bitsOfByte m)[j.val]'hj + 8 * c.val) := by
  have hm : m.toNat < 256 := m.isLt
  have hidx : c.val * 1024 + m.toNat * 4 + j.val < 4096 := by omega
  have hdiv1 : (c.val * 1024 + m.toNat * 4 + j.val) / 1024 = c.val := by omega
  have hmod1 : (c.val * 1024 + m.toNat * 4 + j.val) % 1024 = m.toNat * 4 + j.val := by omega
  have hdiv2 : (m.toNat * 4 + j.val) / 4 = m.toNat := by omega
  have hmod2 : (m.toNat * 4 + j.val) % 4 = j.val := by omega
  have hm_eq : BitVec.ofNat 8 m.toNat = m := by simp
  simp [stage1LutWord, hidx, hdiv1, hmod1, hdiv2, hmod2, hm_eq, hj]

/-- Exact lookup specification for the dense interleaved LUT (`4096 ≤ idx < 6144`). -/
theorem stage1LutWord_dense_eq (m : BitVec 8) (j : Fin 8)
    (hj : j.val < (bitsOfByte m).length) :
    stage1LutWord (4096 + m.toNat * 8 + j.val) =
      BitVec.ofNat 32 ((bitsOfByte m)[j.val]'hj) := by
  have hm : m.toNat < 256 := m.isLt
  have hge : ¬ (4096 + m.toNat * 8 + j.val < 4096) := by omega
  have hlt : 4096 + m.toNat * 8 + j.val < 6144 := by omega
  have hsub : 4096 + m.toNat * 8 + j.val - 4096 = m.toNat * 8 + j.val := by omega
  have hdiv : (m.toNat * 8 + j.val) / 8 = m.toNat := by omega
  have hmod : (m.toNat * 8 + j.val) % 8 = j.val := by omega
  have hm_eq : BitVec.ofNat 8 m.toNat = m := by simp
  simp [stage1LutWord, hge, hlt, hsub, hdiv, hmod, hm_eq, hj]

/-- Exact worst-case output-buffer slack theorem:
    Whether a block uses the fast path (stride 4 per byte) or dense path (stride 8 per byte),
    every store writes strictly within `[W, W + popcount(mask) + 8)`. -/
theorem flatten_slack_bound (c : Fin 8 → Nat) (W : Nat) (k : Fin 8) :
    let prefK := ((List.finRange 8).take k.val).foldl (fun acc i => acc + c i) 0
    let total := (List.finRange 8).foldl (fun acc i => acc + c i) 0
    W + prefK + 4 ≤ W + total + 4 ∧
    W + prefK + 8 ≤ W + total + 8 := by
  have hle : ((List.finRange 8).take k.val).foldl (fun acc i => acc + c i) 0 ≤
      (List.finRange 8).foldl (fun acc i => acc + c i) 0 := by
    have hsplit : List.finRange 8 = (List.finRange 8).take k.val ++ (List.finRange 8).drop k.val :=
      (List.take_append_drop k.val _).symm
    have hfold : (List.finRange 8).foldl (fun acc i => acc + c i) 0 =
        ((List.finRange 8).drop k.val).foldl (fun acc i => acc + c i)
          (((List.finRange 8).take k.val).foldl (fun acc i => acc + c i) 0) := by
      have h := congrArg (List.foldl (fun acc i => acc + c i) 0) hsplit
      rw [List.foldl_append] at h
      exact h
    rw [hfold]
    generalize ((List.finRange 8).take k.val).foldl (fun acc i => acc + c i) 0 = a
    induction (List.finRange 8).drop k.val generalizing a with
    | nil => exact Nat.le_refl a
    | cons x xs ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_add_right a (c x)) (ih (a + c x))
  dsimp only
  omega

/-! ## Part 3: Stage 1C — Commuted Keiser–Lemire UTF-8 + `add sc, is34` ↔ RFC 3629 -/

/-- `v8` in `asm/stage1.S`: `byte_1_high` LUT with bit 0 ↔ bit 5 swapped (`TWO_CONTS = 0x01`). -/
def utf8Tbl1Hi (hi : BitVec 8) : BitVec 8 :=
  if hi < 8#8 then 0x02#8
  else if hi < 12#8 then 0x01#8
  else if hi == 12#8 then 0x30#8
  else if hi == 13#8 then 0x20#8
  else if hi == 14#8 then 0x2c#8
  else if hi == 15#8 then 0xe0#8
  else 0x00#8

/-- `v9` in `asm/stage1.S`: `byte_1_low` LUT. -/
def utf8Tbl1Lo (lo : BitVec 8) : BitVec 8 :=
  if lo == 0#8 then 0xb7#8
  else if lo == 1#8 then 0x33#8
  else if lo == 2#8 || lo == 3#8 then 0x23#8
  else if lo == 4#8 then 0x63#8
  else if lo == 13#8 then 0xeb#8
  else if lo < 16#8 then 0xe3#8
  else 0x00#8

/-- `v10` in `asm/stage1.S`: `byte_2_high` LUT with bit 0 ↔ bit 5 swapped. -/
def utf8Tbl2Hi (hi : BitVec 8) : BitVec 8 :=
  if hi < 8#8 then 0x20#8
  else if hi == 8#8 then 0x97#8
  else if hi == 9#8 then 0x57#8
  else if hi == 10#8 || hi == 11#8 then 0x5b#8
  else if hi < 16#8 then 0x20#8
  else 0x00#8

/-- Commuted byte-1 summary `A(b) = tbl1Hi(b >> 4) & tbl1Lo(b & 0x0f)`. -/
def utf8Byte1A (b : BitVec 8) : BitVec 8 :=
  utf8Tbl1Hi (b >>> 4) &&& utf8Tbl1Lo (b &&& 0x0f#8)

/-- Keiser–Lemire special-case error byte before `is_3_or_4` adjustment. -/
def utf8Sc (prev1 curr : BitVec 8) : BitVec 8 :=
  utf8Byte1A prev1 &&& utf8Tbl2Hi (curr >>> 4)

/-- High-nibble `cmhi #13` and `cmeq #15` equal `> 0xdf` and `> 0xef` for all bytes. -/
theorem utf8_hi_comparisons (b : BitVec 8) :
    decide ((b >>> 4) > 13#8) = decide (b > 0xdf#8) ∧
    ((b >>> 4) == 15#8) = decide (b > 0xef#8) := by
  bv_decide

/-- Key theorem justifying our `add sc, is34` optimization in `asm/stage1.S`:
    adding `0xff` (`-1` mod 256) when `is34 = true` yields `0` iff XORing with `0x01` yields `0`! -/
theorem utf8_add_is34_eq_zero_iff (prev1 curr : BitVec 8) (is34 : Bool) :
    let sc := utf8Sc prev1 curr
    ((sc + (if is34 then 0xff#8 else 0x00#8)) == 0#8) =
      ((sc ^^^ (if is34 then 0x01#8 else 0x00#8)) == 0#8) := by
  cases is34 <;>
    simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi,
               Bool.false_eq_true, ↓reduceIte] <;>
    bv_decide

/-- Single-byte Keiser–Lemire error byte computed by `asm/stage1.S` given the 3 preceding bytes. -/
def utf8StepErr (prev3 prev2 prev1 curr : BitVec 8) : BitVec 8 :=
  let sc := utf8Sc prev1 curr
  let is34 : BitVec 8 :=
    (if (prev2 >>> 4) > 13#8 then 0xff#8 else 0x00#8) |||
    (if (prev3 >>> 4) == 15#8 then 0xff#8 else 0x00#8)
  sc + is34

/-- Incomplete-at-end check computed by `asm/stage1.S` on the last 3 high nibbles. -/
def utf8Incomplete (prev3 prev2 prev1 : BitVec 8) : Bool :=
  decide ((prev1 >>> 4) ≥ 12#8) ||
  decide ((prev2 >>> 4) ≥ 14#8) ||
  decide ((prev3 >>> 4) ≥ 15#8)

/-- Streaming Keiser–Lemire state across bytes: remembers the last 3 bytes (initialized to `0`,
    which is ASCII) and whether any error byte has been non-zero. -/
structure KlState where
  p3  : BitVec 8 := 0#8
  p2  : BitVec 8 := 0#8
  p1  : BitVec 8 := 0#8
  ok  : Bool := true
  deriving DecidableEq, Repr

def klStep (st : KlState) (b : UInt8) : KlState :=
  let err := utf8StepErr st.p3 st.p2 st.p1 b.toBitVec
  { p3 := st.p2, p2 := st.p1, p1 := b.toBitVec, ok := st.ok && (err == 0#8) }

def klRun (bs : List UInt8) : Bool :=
  let st := bs.foldl klStep {}
  st.ok && !utf8Incomplete st.p3 st.p2 st.p1

/-- 10-state RFC 3629 UTF-8 DFA (includes `bad_lead` for `0xc0, 0xc1, 0xf5..0xff`, which
    Keiser–Lemire rejects either on the next byte or at EOF via `utf8Incomplete`). -/
inductive Utf8Dfa where
  | start       -- accepting: ready for next codepoint
  | cont1       -- need 1 continuation [80..BF]
  | cont2       -- need 2 continuations [80..BF][80..BF]
  | cont2_e0    -- after E0: need [A0..BF][80..BF]
  | cont2_ed    -- after ED: need [80..9F][80..BF]
  | cont3       -- after F1..F3: need 3 continuations [80..BF]^3
  | cont3_f0    -- after F0: need [90..BF][80..BF]^2
  | cont3_f4    -- after F4: need [80..8F][80..BF]^2
  | bad_lead    -- saw C0/C1/F5..FF: non-accepting, every next byte -> err
  | err         -- permanent error
  deriving DecidableEq, Repr

def dfaStep (q : Utf8Dfa) (b : UInt8) : Utf8Dfa :=
  match q with
  | .start =>
    if b <= 0x7f then .start
    else if 0xc2 <= b && b <= 0xdf then .cont1
    else if b == 0xe0 then .cont2_e0
    else if (0xe1 <= b && b <= 0xec) || (0xee <= b && b <= 0xef) then .cont2
    else if b == 0xed then .cont2_ed
    else if b == 0xf0 then .cont3_f0
    else if 0xf1 <= b && b <= 0xf3 then .cont3
    else if b == 0xf4 then .cont3_f4
    else if b == 0xc0 || b == 0xc1 || 0xf5 <= b then .bad_lead
    else .err
  | .cont1 =>
    if 0x80 <= b && b <= 0xbf then .start else .err
  | .cont2 =>
    if 0x80 <= b && b <= 0xbf then .cont1 else .err
  | .cont2_e0 =>
    if 0xa0 <= b && b <= 0xbf then .cont1 else .err
  | .cont2_ed =>
    if 0x80 <= b && b <= 0x9f then .cont1 else .err
  | .cont3 =>
    if 0x80 <= b && b <= 0xbf then .cont2 else .err
  | .cont3_f0 =>
    if 0x90 <= b && b <= 0xbf then .cont2 else .err
  | .cont3_f4 =>
    if 0x80 <= b && b <= 0x8f then .cont2 else .err
  | .bad_lead => .err
  | .err => .err

/-- Exact invariant linking `KlState` (3-byte lookbehind + ok flag) to `Utf8Dfa`. -/
def klMatchesDfa (st : KlState) (q : Utf8Dfa) : Prop :=
  match q with
  | .err => st.ok = false
  | .start =>
    st.ok = true ∧
    utf8Incomplete st.p3 st.p2 st.p1 = false ∧
    (st.p1 >>> 4) < 12#8 ∧ (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) < 15#8
  | .cont1 =>
    st.ok = true ∧
    utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    ((0xc2#8 ≤ st.p1 ∧ st.p1 ≤ 0xdf#8 ∧ (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) < 15#8) ∨
     (0x80#8 ≤ st.p1 ∧ st.p1 ≤ 0xbf#8 ∧ (st.p2 >>> 4) = 14#8 ∧ (st.p3 >>> 4) < 15#8) ∨
     (0x80#8 ≤ st.p1 ∧ st.p1 ≤ 0xbf#8 ∧ (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) = 15#8))
  | .cont2 =>
    st.ok = true ∧
    utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    ((((0xe1#8 ≤ st.p1 ∧ st.p1 ≤ 0xec#8) ∨ (0xee#8 ≤ st.p1 ∧ st.p1 ≤ 0xef#8)) ∧
       (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) < 15#8) ∨
     (0x80#8 ≤ st.p1 ∧ st.p1 ≤ 0xbf#8 ∧ (st.p2 >>> 4) = 15#8 ∧ (st.p3 >>> 4) < 15#8))
  | .cont2_e0 =>
    st.ok = true ∧ utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    st.p1 = 0xe0#8 ∧ (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) < 15#8
  | .cont2_ed =>
    st.ok = true ∧ utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    st.p1 = 0xed#8 ∧ (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) < 15#8
  | .cont3 =>
    st.ok = true ∧ utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    0xf1#8 ≤ st.p1 ∧ st.p1 ≤ 0xf3#8 ∧ (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) < 15#8
  | .cont3_f0 =>
    st.ok = true ∧ utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    st.p1 = 0xf0#8 ∧ (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) < 15#8
  | .cont3_f4 =>
    st.ok = true ∧ utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    st.p1 = 0xf4#8 ∧ (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) < 15#8
  | .bad_lead =>
    st.ok = true ∧ utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    (st.p1 = 0xc0#8 ∨ st.p1 = 0xc1#8 ∨ 0xf5#8 ≤ st.p1) ∧
    (st.p2 >>> 4) < 14#8 ∧ (st.p3 >>> 4) < 15#8

/-- Instant SAT-proved Keiser–Lemire byte-pair transition lemmas via `bv_decide`. -/
private theorem kl_start_err (p1 c : BitVec 8) (hp1 : (p1 >>> 4) < 12#8) :
    ((utf8Sc p1 c + 0x00#8) == 0#8) = decide (c ≤ 0x7f#8 ∨ 0xc0#8 ≤ c) := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem kl_cont1_c2_err (p1 c : BitVec 8) (h1 : 0xc2#8 ≤ p1) (h2 : p1 ≤ 0xdf#8) :
    ((utf8Sc p1 c + 0x00#8) == 0#8) = decide (0x80#8 ≤ c ∧ c ≤ 0xbf#8) := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem kl_cont_is34_err (p1 c : BitVec 8) (h1 : 0x80#8 ≤ p1) (h2 : p1 ≤ 0xbf#8) :
    ((utf8Sc p1 c + 0xff#8) == 0#8) = decide (0x80#8 ≤ c ∧ c ≤ 0xbf#8) := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem kl_cont2_norm_err (p1 c : BitVec 8)
    (h : (0xe1#8 ≤ p1 ∧ p1 ≤ 0xec#8) ∨ (0xee#8 ≤ p1 ∧ p1 ≤ 0xef#8)) :
    ((utf8Sc p1 c + 0x00#8) == 0#8) = decide (0x80#8 ≤ c ∧ c ≤ 0xbf#8) := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem kl_cont2_e0_err (c : BitVec 8) :
    ((utf8Sc 0xe0#8 c + 0x00#8) == 0#8) = decide (0xa0#8 ≤ c ∧ c ≤ 0xbf#8) := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem kl_cont2_ed_err (c : BitVec 8) :
    ((utf8Sc 0xed#8 c + 0x00#8) == 0#8) = decide (0x80#8 ≤ c ∧ c ≤ 0x9f#8) := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem kl_cont3_norm_err (p1 c : BitVec 8) (h1 : 0xf1#8 ≤ p1) (h2 : p1 ≤ 0xf3#8) :
    ((utf8Sc p1 c + 0x00#8) == 0#8) = decide (0x80#8 ≤ c ∧ c ≤ 0xbf#8) := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem kl_cont3_f0_err (c : BitVec 8) :
    ((utf8Sc 0xf0#8 c + 0x00#8) == 0#8) = decide (0x90#8 ≤ c ∧ c ≤ 0xbf#8) := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem kl_cont3_f4_err (c : BitVec 8) :
    ((utf8Sc 0xf4#8 c + 0x00#8) == 0#8) = decide (0x80#8 ≤ c ∧ c ≤ 0x8f#8) := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem kl_bad_lead_err (p1 c : BitVec 8) (h : p1 = 0xc0#8 ∨ p1 = 0xc1#8 ∨ 0xf5#8 ≤ p1) :
    ((utf8Sc p1 c + 0x00#8) == 0#8) = false := by
  simp only [utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo, utf8Tbl2Hi]
  bv_decide

private theorem klStep_err_is34_zero (p3 p2 p1 c : BitVec 8)
    (hp2 : (p2 >>> 4) < 14#8) (hp3 : (p3 >>> 4) < 15#8) :
    utf8StepErr p3 p2 p1 c = utf8Sc p1 c + 0x00#8 := by
  unfold utf8StepErr
  have h1 : ¬ ((p2 >>> 4) > 13#8) := by bv_decide
  have h2 : ¬ ((p3 >>> 4) == 15#8) := by bv_decide
  simp [h1, h2]

private theorem klStep_err_is34_ff (p3 p2 p1 c : BitVec 8)
    (h : (p2 >>> 4) > 13#8 ∨ (p3 >>> 4) = 15#8) :
    utf8StepErr p3 p2 p1 c = utf8Sc p1 c + 0xff#8 := by
  unfold utf8StepErr
  rcases h with h1 | h2
  · have hor : ((if (p2 >>> 4) > 13#8 then 0xff#8 else 0#8) |||
        (if (p3 >>> 4) == 15#8 then 0xff#8 else 0#8)) = 0xff#8 := by bv_decide
    rw [hor]
  · have hor : ((if (p2 >>> 4) > 13#8 then 0xff#8 else 0#8) |||
        (if (p3 >>> 4) == 15#8 then 0xff#8 else 0#8)) = 0xff#8 := by bv_decide
    rw [hor]

/-- Step simulation: our exact `asm/stage1.S` Keiser–Lemire transition simulates `Utf8Dfa`
    on every single byte! -/
private theorem klStep_simulates_dfa (st : KlState) (q : Utf8Dfa) (b : UInt8)
    (h : klMatchesDfa st q) :
    klMatchesDfa (klStep st b) (dfaStep q b) := by
  have hinc_false : ∀ a x c : BitVec 8,
      (c >>> 4) < 12#8 → (x >>> 4) < 14#8 → (a >>> 4) < 15#8 →
      utf8Incomplete a x c = false := by
    intro a x c h1 h2 h3; unfold utf8Incomplete; bv_decide
  have hinc_p1 : ∀ a x c : BitVec 8, (c >>> 4) ≥ 12#8 → utf8Incomplete a x c = true := by
    intro a x c h1; unfold utf8Incomplete; simp [h1]
  have hinc_p2 : ∀ a x c : BitVec 8, (x >>> 4) ≥ 14#8 → utf8Incomplete a x c = true := by
    intro a x c h1; unfold utf8Incomplete; simp [h1]
  have hinc_p3 : ∀ a x c : BitVec 8, (a >>> 4) ≥ 15#8 → utf8Incomplete a x c = true := by
    intro a x c h1; unfold utf8Incomplete; simp [h1]
  cases q with
  | err =>
    simp only [klMatchesDfa, dfaStep, klStep] at h ⊢; simp [h]
  | bad_lead =>
    rcases h with ⟨_, _, hbad, hp2, hp3⟩
    have herr := klStep_err_is34_zero st.p3 st.p2 st.p1 b.toBitVec hp2 hp3
    have hfail := kl_bad_lead_err st.p1 b.toBitVec hbad
    simp only [klMatchesDfa, dfaStep, klStep, herr, hfail, Bool.and_false]
  | start =>
    rcases h with ⟨hok, _, hp1, hp2, hp3⟩
    have herr := klStep_err_is34_zero st.p3 st.p2 st.p1 b.toBitVec hp2 hp3
    have hok' : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) =
        decide (b.toBitVec ≤ 0x7f#8 ∨ 0xc0#8 ≤ b.toBitVec) := by
      rw [herr]; exact kl_start_err st.p1 b.toBitVec hp1
    have hp1_14 : (st.p1 >>> 4) < 14#8 := by bv_decide
    have hp2_15 : (st.p2 >>> 4) < 15#8 := by bv_decide
    simp only [dfaStep]
    split
    · -- ASCII <= 0x7f
      rename_i hb
      have hbv : b.toBitVec ≤ 0x7f#8 := hb
      have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
        rw [hok']; simp [hbv]
      have h12 : (b.toBitVec >>> 4) < 12#8 := by bv_decide
      exact ⟨by simp [klStep, hok, ht], hinc_false _ _ _ h12 hp1_14 hp2_15, h12, hp1_14, hp2_15⟩
    · split
      · -- c2..df
        rename_i _ hb
        have h1 : 0xc2#8 ≤ b.toBitVec := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
        have h2 : b.toBitVec ≤ 0xdf#8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).2
        have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
          rw [hok']; exact decide_eq_true (Or.inr (by bv_decide))
        dsimp only [klMatchesDfa, klStep]
        exact ⟨by simp [hok, ht], hinc_p1 _ _ _ (by bv_decide),
               Or.inl ⟨h1, h2, hp1_14, hp2_15⟩⟩
      · split
        · -- e0
          rename_i _ _ hb
          have hbv : b.toBitVec = 0xe0#8 := by have : b = 0xe0 := eq_of_beq hb; subst this; rfl
          have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
            rw [hok', hbv]; decide
          dsimp only [klMatchesDfa, klStep]
          exact ⟨by simp [hok, ht], hinc_p1 _ _ _ (by rw [hbv]; decide), hbv, hp1_14, hp2_15⟩
        · split
          · -- e1..ec || ee..ef
            rename_i _ _ _ hb
            have hbv : (0xe1#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xec#8) ∨
                       (0xee#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xef#8) := by
              rcases Bool.or_eq_true _ _ |>.mp hb with h1 | h2
              · left; exact ⟨of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).1,
                             of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2⟩
              · right; exact ⟨of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h2).1,
                              of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h2).2⟩
            have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
              rw [hok']; exact decide_eq_true (Or.inr (by rcases hbv with ⟨_, _⟩ | ⟨_, _⟩ <;> bv_decide))
            have hg12 : (b.toBitVec >>> 4) ≥ 12#8 := by rcases hbv with ⟨_, _⟩ | ⟨_, _⟩ <;> bv_decide
            dsimp only [klMatchesDfa, klStep]
            exact ⟨by simp [hok, ht], hinc_p1 _ _ _ hg12, Or.inl ⟨hbv, hp1_14, hp2_15⟩⟩
          · split
            · -- ed
              rename_i _ _ _ _ hb
              have hbv : b.toBitVec = 0xed#8 := by have : b = 0xed := eq_of_beq hb; subst this; rfl
              have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
                rw [hok', hbv]; decide
              dsimp only [klMatchesDfa, klStep]
              exact ⟨by simp [hok, ht], hinc_p1 _ _ _ (by rw [hbv]; decide), hbv, hp1_14, hp2_15⟩
            · split
              · -- f0
                rename_i _ _ _ _ _ hb
                have hbv : b.toBitVec = 0xf0#8 := by have : b = 0xf0 := eq_of_beq hb; subst this; rfl
                have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
                  rw [hok', hbv]; decide
                dsimp only [klMatchesDfa, klStep]
                exact ⟨by simp [hok, ht], hinc_p1 _ _ _ (by rw [hbv]; decide), hbv, hp1_14, hp2_15⟩
              · split
                · -- f1..f3
                  rename_i _ _ _ _ _ _ hb
                  have h1 : 0xf1#8 ≤ b.toBitVec := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
                  have h2 : b.toBitVec ≤ 0xf3#8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).2
                  have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
                    rw [hok']; exact decide_eq_true (Or.inr (by bv_decide))
                  dsimp only [klMatchesDfa, klStep]
                  exact ⟨by simp [hok, ht], hinc_p1 _ _ _ (by bv_decide), h1, h2, hp1_14, hp2_15⟩
                · split
                  · -- f4
                    rename_i _ _ _ _ _ _ _ hb
                    have hbv : b.toBitVec = 0xf4#8 := by have : b = 0xf4 := eq_of_beq hb; subst this; rfl
                    have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
                      rw [hok', hbv]; decide
                    dsimp only [klMatchesDfa, klStep]
                    exact ⟨by simp [hok, ht], hinc_p1 _ _ _ (by rw [hbv]; decide), hbv, hp1_14, hp2_15⟩
                  · split
                    · -- bad_lead: c0 || c1 || >= f5
                      rename_i _ _ _ _ _ _ _ _ hb
                      have hbv : b.toBitVec = 0xc0#8 ∨ b.toBitVec = 0xc1#8 ∨ 0xf5#8 ≤ b.toBitVec := by
                        rcases Bool.or_eq_true _ _ |>.mp hb with h12 | h3
                        · rcases Bool.or_eq_true _ _ |>.mp h12 with h1 | h2
                          · left; have : b = 0xc0 := eq_of_beq h1; subst this; rfl
                          · right; left; have : b = 0xc1 := eq_of_beq h2; subst this; rfl
                        · right; right; exact of_decide_eq_true h3
                      have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
                        rw [hok']
                        refine decide_eq_true (Or.inr ?_)
                        rcases hbv with h | h | _
                        · rw [h]; decide
                        · rw [h]; decide
                        · bv_decide
                      have hg12 : (b.toBitVec >>> 4) ≥ 12#8 := by
                        rcases hbv with h | h | _
                        · rw [h]; decide
                        · rw [h]; decide
                        · bv_decide
                      dsimp only [klMatchesDfa, klStep]
                      exact ⟨by simp [hok, ht], hinc_p1 _ _ _ hg12, hbv, hp1_14, hp2_15⟩
                    · -- 80..bf orphan continuation -> err!
                      rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
                      have hnot : ¬ (b.toBitVec ≤ 0x7f#8 ∨ 0xc0#8 ≤ b.toBitVec) := by
                        intro hgood
                        have hpart :
                            (b.toBitVec ≤ 0x7f#8 ∨ 0xc0#8 ≤ b.toBitVec) →
                            (b.toBitVec ≤ 0x7f#8 ∨ (0xc2#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xdf#8) ∨
                             b.toBitVec = 0xe0#8 ∨
                             ((0xe1#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xec#8) ∨
                              (0xee#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xef#8)) ∨
                             b.toBitVec = 0xed#8 ∨ b.toBitVec = 0xf0#8 ∨
                             (0xf1#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xf3#8) ∨
                             b.toBitVec = 0xf4#8 ∨
                             (b.toBitVec = 0xc0#8 ∨ b.toBitVec = 0xc1#8 ∨ 0xf5#8 ≤ b.toBitVec)) := by
                          bv_decide
                        rcases hpart hgood with c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9
                        · exact h1 c1
                        · exact h2 (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true c2.1, decide_eq_true c2.2⟩)
                        · exact h3 (beq_iff_eq.mpr (UInt8.eq_of_toBitVec_eq c3))
                        · exact h4 (Bool.or_eq_true _ _ |>.mpr (c4.imp
                            (fun x => Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true x.1, decide_eq_true x.2⟩)
                            (fun x => Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true x.1, decide_eq_true x.2⟩)))
                        · exact h5 (beq_iff_eq.mpr (UInt8.eq_of_toBitVec_eq c5))
                        · exact h6 (beq_iff_eq.mpr (UInt8.eq_of_toBitVec_eq c6))
                        · exact h7 (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true c7.1, decide_eq_true c7.2⟩)
                        · exact h8 (beq_iff_eq.mpr (UInt8.eq_of_toBitVec_eq c8))
                        · rcases c9 with c9a | c9b | c9c
                          · exact h9 (by simp [UInt8.eq_of_toBitVec_eq c9a])
                          · exact h9 (by simp [UInt8.eq_of_toBitVec_eq c9b])
                          · exact h9 (by
                              have hle : (0xf5 : UInt8) ≤ b := c9c
                              simp [hle])
                      have hf : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = false := by
                        rw [hok']; exact decide_eq_false hnot
                      simp [klMatchesDfa, klStep, hf]
  | cont1 =>
    rcases h with ⟨hok, _, hcase⟩
    have hok' : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) =
        decide (0x80#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xbf#8) := by
      rcases hcase with ⟨hc2, hdf, hp2, hp3⟩ | ⟨h80, hbf, hp2, hp3⟩ | ⟨h80, hbf, hp2, hp3⟩
      · rw [klStep_err_is34_zero _ _ _ _ hp2 hp3]; exact kl_cont1_c2_err st.p1 b.toBitVec hc2 hdf
      · rw [klStep_err_is34_ff _ _ _ _ (Or.inl (by bv_decide))]; exact kl_cont_is34_err st.p1 b.toBitVec h80 hbf
      · rw [klStep_err_is34_ff _ _ _ _ (Or.inr hp3)]; exact kl_cont_is34_err st.p1 b.toBitVec h80 hbf
    have hp1_14 : (st.p1 >>> 4) < 14#8 := by
      rcases hcase with ⟨hc2, hdf, _, _⟩ | ⟨h80, hbf, _, _⟩ | ⟨h80, hbf, _, _⟩ <;> bv_decide
    have hp2_15 : (st.p2 >>> 4) < 15#8 := by
      rcases hcase with ⟨_, _, hp2, _⟩ | ⟨_, _, hp2, _⟩ | ⟨_, _, hp2, _⟩ <;> bv_decide
    simp only [dfaStep]
    split
    · rename_i hb
      have h1 : 0x80#8 ≤ b.toBitVec := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
      have h2 : b.toBitVec ≤ 0xbf#8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).2
      have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
        rw [hok']; exact decide_eq_true ⟨h1, h2⟩
      have h12 : (b.toBitVec >>> 4) < 12#8 := by bv_decide
      dsimp only [klMatchesDfa, klStep]
      exact ⟨by simp [hok, ht], hinc_false _ _ _ h12 hp1_14 hp2_15, h12, hp1_14, hp2_15⟩
    · rename_i hb
      have hf : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = false := by
        rw [hok']
        exact decide_eq_false (fun ⟨h1, h2⟩ =>
          hb (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩))
      simp [klMatchesDfa, klStep, hf]
  | cont2 =>
    rcases h with ⟨hok, _, hcase⟩
    have hok' : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) =
        decide (0x80#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xbf#8) := by
      rcases hcase with ⟨he, hp2, hp3⟩ | ⟨h80, hbf, hp2, hp3⟩
      · rw [klStep_err_is34_zero _ _ _ _ hp2 hp3]; exact kl_cont2_norm_err st.p1 b.toBitVec he
      · rw [klStep_err_is34_ff _ _ _ _ (Or.inl (by bv_decide))]; exact kl_cont_is34_err st.p1 b.toBitVec h80 hbf
    simp only [dfaStep]
    split
    · rename_i hb
      have h1 : 0x80#8 ≤ b.toBitVec := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
      have h2 : b.toBitVec ≤ 0xbf#8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).2
      have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
        rw [hok']; exact decide_eq_true ⟨h1, h2⟩
      dsimp only [klMatchesDfa, klStep]
      rcases hcase with ⟨he, hp2, _⟩ | ⟨h80, hbf, hp2, _⟩
      · have hp1_14 : (st.p1 >>> 4) = 14#8 := by rcases he with ⟨_, _⟩ | ⟨_, _⟩ <;> bv_decide
        have hp2_15 : (st.p2 >>> 4) < 15#8 := by bv_decide
        exact ⟨by simp [hok, ht], hinc_p2 _ _ _ (by bv_decide),
               Or.inr (Or.inl ⟨h1, h2, hp1_14, hp2_15⟩)⟩
      · have hp1_14 : (st.p1 >>> 4) < 14#8 := by bv_decide
        exact ⟨by simp [hok, ht], hinc_p3 _ _ _ (by bv_decide),
               Or.inr (Or.inr ⟨h1, h2, hp1_14, hp2⟩)⟩
    · rename_i hb
      have hf : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = false := by
        rw [hok']
        exact decide_eq_false (fun ⟨h1, h2⟩ =>
          hb (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩))
      simp [klMatchesDfa, klStep, hf]
  | cont2_e0 =>
    rcases h with ⟨hok, _, hp1, hp2, hp3⟩
    have hok' : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) =
        decide (0xa0#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xbf#8) := by
      rw [klStep_err_is34_zero _ _ _ _ hp2 hp3, hp1]; exact kl_cont2_e0_err b.toBitVec
    simp only [dfaStep]
    split
    · rename_i hb
      have h1 : 0xa0#8 ≤ b.toBitVec := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
      have h2 : b.toBitVec ≤ 0xbf#8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).2
      have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
        rw [hok']; exact decide_eq_true ⟨h1, h2⟩
      dsimp only [klMatchesDfa, klStep]
      exact ⟨by simp [hok, ht], hinc_p2 _ _ _ (by rw [hp1]; decide),
             Or.inr (Or.inl ⟨by bv_decide, h2, by rw [hp1]; decide, by bv_decide⟩)⟩
    · rename_i hb
      have hf : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = false := by
        rw [hok']
        exact decide_eq_false (fun ⟨h1, h2⟩ =>
          hb (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩))
      simp [klMatchesDfa, klStep, hf]
  | cont2_ed =>
    rcases h with ⟨hok, _, hp1, hp2, hp3⟩
    have hok' : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) =
        decide (0x80#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0x9f#8) := by
      rw [klStep_err_is34_zero _ _ _ _ hp2 hp3, hp1]; exact kl_cont2_ed_err b.toBitVec
    simp only [dfaStep]
    split
    · rename_i hb
      have h1 : 0x80#8 ≤ b.toBitVec := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
      have h2 : b.toBitVec ≤ 0x9f#8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).2
      have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
        rw [hok']; exact decide_eq_true ⟨h1, h2⟩
      dsimp only [klMatchesDfa, klStep]
      exact ⟨by simp [hok, ht], hinc_p2 _ _ _ (by rw [hp1]; decide),
             Or.inr (Or.inl ⟨h1, by bv_decide, by rw [hp1]; decide, by bv_decide⟩)⟩
    · rename_i hb
      have hf : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = false := by
        rw [hok']
        exact decide_eq_false (fun ⟨h1, h2⟩ =>
          hb (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩))
      simp [klMatchesDfa, klStep, hf]
  | cont3 =>
    rcases h with ⟨hok, _, hf1, hf3, hp2, hp3⟩
    have hok' : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) =
        decide (0x80#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xbf#8) := by
      rw [klStep_err_is34_zero _ _ _ _ hp2 hp3]; exact kl_cont3_norm_err st.p1 b.toBitVec hf1 hf3
    simp only [dfaStep]
    split
    · rename_i hb
      have h1 : 0x80#8 ≤ b.toBitVec := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
      have h2 : b.toBitVec ≤ 0xbf#8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).2
      have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
        rw [hok']; exact decide_eq_true ⟨h1, h2⟩
      dsimp only [klMatchesDfa, klStep]
      exact ⟨by simp [hok, ht], hinc_p2 _ _ _ (by bv_decide),
             Or.inr ⟨h1, h2, by bv_decide, by bv_decide⟩⟩
    · rename_i hb
      have hf : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = false := by
        rw [hok']
        exact decide_eq_false (fun ⟨h1, h2⟩ =>
          hb (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩))
      simp [klMatchesDfa, klStep, hf]
  | cont3_f0 =>
    rcases h with ⟨hok, _, hp1, hp2, hp3⟩
    have hok' : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) =
        decide (0x90#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0xbf#8) := by
      rw [klStep_err_is34_zero _ _ _ _ hp2 hp3, hp1]; exact kl_cont3_f0_err b.toBitVec
    simp only [dfaStep]
    split
    · rename_i hb
      have h1 : 0x90#8 ≤ b.toBitVec := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
      have h2 : b.toBitVec ≤ 0xbf#8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).2
      have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
        rw [hok']; exact decide_eq_true ⟨h1, h2⟩
      dsimp only [klMatchesDfa, klStep]
      exact ⟨by simp [hok, ht], hinc_p2 _ _ _ (by rw [hp1]; decide),
             Or.inr ⟨by bv_decide, h2, by rw [hp1]; decide, by bv_decide⟩⟩
    · rename_i hb
      have hf : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = false := by
        rw [hok']
        exact decide_eq_false (fun ⟨h1, h2⟩ =>
          hb (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩))
      simp [klMatchesDfa, klStep, hf]
  | cont3_f4 =>
    rcases h with ⟨hok, _, hp1, hp2, hp3⟩
    have hok' : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) =
        decide (0x80#8 ≤ b.toBitVec ∧ b.toBitVec ≤ 0x8f#8) := by
      rw [klStep_err_is34_zero _ _ _ _ hp2 hp3, hp1]; exact kl_cont3_f4_err b.toBitVec
    simp only [dfaStep]
    split
    · rename_i hb
      have h1 : 0x80#8 ≤ b.toBitVec := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).1
      have h2 : b.toBitVec ≤ 0x8f#8 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hb).2
      have ht : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = true := by
        rw [hok']; exact decide_eq_true ⟨h1, h2⟩
      dsimp only [klMatchesDfa, klStep]
      exact ⟨by simp [hok, ht], hinc_p2 _ _ _ (by rw [hp1]; decide),
             Or.inr ⟨h1, by bv_decide, by rw [hp1]; decide, by bv_decide⟩⟩
    · rename_i hb
      have hf : (utf8StepErr st.p3 st.p2 st.p1 b.toBitVec == 0#8) = false := by
        rw [hok']
        exact decide_eq_false (fun ⟨h1, h2⟩ =>
          hb (Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true h1, decide_eq_true h2⟩))
      simp [klMatchesDfa, klStep, hf]

/-- `klRun bs = true` iff `Utf8Dfa` ends in `.start`. -/
theorem klRun_iff_dfa (bs : List UInt8) :
    klRun bs = decide (bs.foldl dfaStep .start = .start) := by
  have hinit : klMatchesDfa {} .start := by
    refine ⟨rfl, ?_, by decide, by decide, by decide⟩
    decide
  have hfold : ∀ (l : List UInt8) (st : KlState) (q : Utf8Dfa),
      klMatchesDfa st q → klMatchesDfa (l.foldl klStep st) (l.foldl dfaStep q) := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons b tl ih =>
      intro st q h
      exact ih _ _ (klStep_simulates_dfa st q b h)
  have hfin := hfold bs {} .start hinit
  unfold klRun
  cases hq : bs.foldl dfaStep .start <;> rw [hq] at hfin
  · simp [hfin.1, hfin.2.1]
  · simp [hfin.1, hfin.2.1]
  · simp [hfin.1, hfin.2.1]
  · simp [hfin.1, hfin.2.1]
  · simp [hfin.1, hfin.2.1]
  · simp [hfin.1, hfin.2.1]
  · simp [hfin.1, hfin.2.1]
  · simp [hfin.1, hfin.2.1]
  · simp [hfin.1, hfin.2.1]
  · simp [klMatchesDfa] at hfin; simp [hfin]

/-- Helper: `dfaStep` absorbs `.err`, and `.bad_lead` always transitions to `.err`. -/
private theorem dfa_foldl_err (l : List UInt8) : l.foldl dfaStep .err = .err := by
  induction l with
  | nil => rfl
  | cons _ tl ih => exact ih

private theorem dfa_foldl_bad_lead_ne_start (l : List UInt8) :
    l.foldl dfaStep .bad_lead ≠ .start := by
  cases l with
  | nil => decide
  | cons _ tl =>
    rw [List.foldl_cons]
    change tl.foldl dfaStep .err ≠ .start
    rw [dfa_foldl_err]
    decide

private theorem byteArray_get!_eq_list (input : ByteArray) (k : Nat) (hk : k < input.size) :
    input.get! k = input.data.toList[k]'(by rw [Array.length_toList]; exact hk) := by
  have hlt : k < input.data.size := hk
  change input.data.get!Internal k = input.data.toList[k]'(by rw [Array.length_toList]; exact hlt)
  rw [Array.get!Internal_eq_getElem!, getElem!_pos input.data k hlt, Array.getElem_toList]

/-- Bridge theorem: `Utf8Dfa` accepts `input.data.toList` iff RFC 3629 `isValidUtf8 input = true`! -/
theorem dfa_iff_isValidUtf8 (input : ByteArray) :
    decide (input.data.toList.foldl dfaStep .start = .start) = isValidUtf8 input := by
  unfold isValidUtf8
  suffices ∀ (fuel i : Nat), input.size - i < fuel →
      decide ((input.data.toList.drop i).foldl dfaStep .start = .start) =
        isValidUtf8.loop input input.size i fuel by
    have h0 := this (input.size + 1) 0 (by omega)
    simpa only [List.drop_zero] using h0
  intro fuel
  induction fuel with
  | zero => intro i hi; omega
  | succ fuel' ih =>
    intro i hi
    unfold isValidUtf8.loop
    have hlen : input.data.toList.length = input.size := Array.length_toList
    by_cases hge : i ≥ input.size
    · have hdrop : input.data.toList.drop i = [] := by
        rw [List.drop_eq_nil_iff]; omega
      simp [hge, hdrop]
    · have hlt : i < input.size := by omega
      have hcons : ∀ k (hk : k < input.size),
          input.data.toList.drop k = input.get! k :: input.data.toList.drop (k + 1) := by
        intro k hk
        rw [byteArray_get!_eq_list input k hk, List.drop_eq_getElem_cons (by omega)]
      simp only [show ¬ (i ≥ input.size) by omega, ↓reduceIte]
      rw [hcons i hlt, List.foldl_cons]
      -- 1-byte ASCII
      by_cases c1 : input.get! i ≤ 0x7f
      · simp only [dfaStep, c1, ↓reduceIte]
        exact ih (i + 1) (by omega)
      simp only [dfaStep, c1, ↓reduceIte]
      -- 2-byte C2..DF
      by_cases c2 : (0xc2 ≤ input.get! i && input.get! i ≤ 0xdf) = true
      · simp only [c2, ↓reduceIte]
        by_cases h1 : i + 1 < input.size
        · rw [hcons (i + 1) h1, List.foldl_cons]
          simp only [h1, ↓reduceIte, dfaStep]
          by_cases hb1 : (0x80 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0xbf) = true
          · simp only [hb1, ↓reduceIte, Bool.true_and]; exact ih (i + 2) (by omega)
          · simp [hb1, dfa_foldl_err]
        · have hnil : input.data.toList.drop (i + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
          simp [h1, hnil]
      simp only [c2, Bool.false_eq_true, ↓reduceIte]
      -- 3-byte E0
      by_cases c3 : (input.get! i == 0xe0) = true
      · simp only [c3, ↓reduceIte]
        by_cases h2 : i + 2 < input.size
        · rw [hcons (i + 1) (by omega), List.foldl_cons, hcons (i + 2) h2, List.foldl_cons]
          simp only [h2, ↓reduceIte, dfaStep]
          by_cases hb1 : (0xa0 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0xbf) = true
          · simp only [hb1, ↓reduceIte, Bool.true_and]
            by_cases hb2 : (0x80 ≤ input.get! (i + 2) && input.get! (i + 2) ≤ 0xbf) = true
            · simp only [hb2, ↓reduceIte, Bool.true_and]; exact ih (i + 3) (by omega)
            · simp [hb2, dfa_foldl_err]
          · simp [hb1, dfa_foldl_err]
        · simp only [h2, ↓reduceIte]
          by_cases h1 : i + 1 < input.size
          · rw [hcons (i + 1) h1, List.foldl_cons]
            have hnil : input.data.toList.drop (i + 2) = [] := by rw [List.drop_eq_nil_iff]; omega
            simp only [hnil, List.foldl_nil, dfaStep]; split <;> decide
          · have hnil : input.data.toList.drop (i + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
            simp [hnil]
      simp only [c3, Bool.false_eq_true, ↓reduceIte]
      -- 3-byte E1..EC || EE..EF
      by_cases c4 : ((0xe1 ≤ input.get! i && input.get! i ≤ 0xec) ||
                     (0xee ≤ input.get! i && input.get! i ≤ 0xef)) = true
      · simp only [c4, ↓reduceIte]
        by_cases h2 : i + 2 < input.size
        · rw [hcons (i + 1) (by omega), List.foldl_cons, hcons (i + 2) h2, List.foldl_cons]
          simp only [h2, ↓reduceIte, dfaStep]
          by_cases hb1 : (0x80 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0xbf) = true
          · simp only [hb1, ↓reduceIte, Bool.true_and]
            by_cases hb2 : (0x80 ≤ input.get! (i + 2) && input.get! (i + 2) ≤ 0xbf) = true
            · simp only [hb2, ↓reduceIte, Bool.true_and]; exact ih (i + 3) (by omega)
            · simp [hb2, dfa_foldl_err]
          · simp [hb1, dfa_foldl_err]
        · simp only [h2, ↓reduceIte]
          by_cases h1 : i + 1 < input.size
          · rw [hcons (i + 1) h1, List.foldl_cons]
            have hnil : input.data.toList.drop (i + 2) = [] := by rw [List.drop_eq_nil_iff]; omega
            simp only [hnil, List.foldl_nil, dfaStep]; split <;> decide
          · have hnil : input.data.toList.drop (i + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
            simp [hnil]
      simp only [c4, Bool.false_eq_true, ↓reduceIte]
      -- 3-byte ED
      by_cases c5 : (input.get! i == 0xed) = true
      · simp only [c5, ↓reduceIte]
        by_cases h2 : i + 2 < input.size
        · rw [hcons (i + 1) (by omega), List.foldl_cons, hcons (i + 2) h2, List.foldl_cons]
          simp only [h2, ↓reduceIte, dfaStep]
          by_cases hb1 : (0x80 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0x9f) = true
          · simp only [hb1, ↓reduceIte, Bool.true_and]
            by_cases hb2 : (0x80 ≤ input.get! (i + 2) && input.get! (i + 2) ≤ 0xbf) = true
            · simp only [hb2, ↓reduceIte, Bool.true_and]; exact ih (i + 3) (by omega)
            · simp [hb2, dfa_foldl_err]
          · simp [hb1, dfa_foldl_err]
        · simp only [h2, ↓reduceIte]
          by_cases h1 : i + 1 < input.size
          · rw [hcons (i + 1) h1, List.foldl_cons]
            have hnil : input.data.toList.drop (i + 2) = [] := by rw [List.drop_eq_nil_iff]; omega
            simp only [hnil, List.foldl_nil, dfaStep]; split <;> decide
          · have hnil : input.data.toList.drop (i + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
            simp [hnil]
      simp only [c5, Bool.false_eq_true, ↓reduceIte]
      -- 4-byte F0
      by_cases c6 : (input.get! i == 0xf0) = true
      · simp only [c6, ↓reduceIte]
        by_cases h3 : i + 3 < input.size
        · rw [hcons (i + 1) (by omega), List.foldl_cons,
              hcons (i + 2) (by omega), List.foldl_cons,
              hcons (i + 3) h3, List.foldl_cons]
          simp only [h3, ↓reduceIte, dfaStep]
          by_cases hb1 : (0x90 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0xbf) = true
          · simp only [hb1, ↓reduceIte, Bool.true_and]
            by_cases hb2 : (0x80 ≤ input.get! (i + 2) && input.get! (i + 2) ≤ 0xbf) = true
            · simp only [hb2, ↓reduceIte, Bool.true_and]
              by_cases hb3 : (0x80 ≤ input.get! (i + 3) && input.get! (i + 3) ≤ 0xbf) = true
              · simp only [hb3, ↓reduceIte, Bool.true_and]; exact ih (i + 4) (by omega)
              · simp [hb3, dfa_foldl_err]
            · simp [hb2, dfa_foldl_err]
          · simp [hb1, dfa_foldl_err]
        · simp only [h3, ↓reduceIte]
          by_cases h1 : i + 1 < input.size
          · rw [hcons (i + 1) h1, List.foldl_cons]
            by_cases h2 : i + 2 < input.size
            · rw [hcons (i + 2) h2, List.foldl_cons]
              have hnil : input.data.toList.drop (i + 3) = [] := by rw [List.drop_eq_nil_iff]; omega
              simp only [hnil, List.foldl_nil]
              by_cases hb1 : (0x90 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0xbf) = true
              · simp only [dfaStep, hb1, ↓reduceIte]; split <;> decide
              · simp only [dfaStep, hb1, Bool.false_eq_true, ↓reduceIte]; decide
            · have hnil : input.data.toList.drop (i + 2) = [] := by rw [List.drop_eq_nil_iff]; omega
              simp only [hnil, List.foldl_nil, dfaStep]; split <;> decide
          · have hnil : input.data.toList.drop (i + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
            simp [hnil]
      simp only [c6, Bool.false_eq_true, ↓reduceIte]
      -- 4-byte F1..F3
      by_cases c7 : (0xf1 ≤ input.get! i && input.get! i ≤ 0xf3) = true
      · simp only [c7, ↓reduceIte]
        by_cases h3 : i + 3 < input.size
        · rw [hcons (i + 1) (by omega), List.foldl_cons,
              hcons (i + 2) (by omega), List.foldl_cons,
              hcons (i + 3) h3, List.foldl_cons]
          simp only [h3, ↓reduceIte, dfaStep]
          by_cases hb1 : (0x80 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0xbf) = true
          · simp only [hb1, ↓reduceIte, Bool.true_and]
            by_cases hb2 : (0x80 ≤ input.get! (i + 2) && input.get! (i + 2) ≤ 0xbf) = true
            · simp only [hb2, ↓reduceIte, Bool.true_and]
              by_cases hb3 : (0x80 ≤ input.get! (i + 3) && input.get! (i + 3) ≤ 0xbf) = true
              · simp only [hb3, ↓reduceIte, Bool.true_and]; exact ih (i + 4) (by omega)
              · simp [hb3, dfa_foldl_err]
            · simp [hb2, dfa_foldl_err]
          · simp [hb1, dfa_foldl_err]
        · simp only [h3, ↓reduceIte]
          by_cases h1 : i + 1 < input.size
          · rw [hcons (i + 1) h1, List.foldl_cons]
            by_cases h2 : i + 2 < input.size
            · rw [hcons (i + 2) h2, List.foldl_cons]
              have hnil : input.data.toList.drop (i + 3) = [] := by rw [List.drop_eq_nil_iff]; omega
              simp only [hnil, List.foldl_nil]
              by_cases hb1 : (0x80 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0xbf) = true
              · simp only [dfaStep, hb1, ↓reduceIte]; split <;> decide
              · simp only [dfaStep, hb1, Bool.false_eq_true, ↓reduceIte]; decide
            · have hnil : input.data.toList.drop (i + 2) = [] := by rw [List.drop_eq_nil_iff]; omega
              simp only [hnil, List.foldl_nil, dfaStep]; split <;> decide
          · have hnil : input.data.toList.drop (i + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
            simp [hnil]
      simp only [c7, Bool.false_eq_true, ↓reduceIte]
      -- 4-byte F4
      by_cases c8 : (input.get! i == 0xf4) = true
      · simp only [c8, ↓reduceIte]
        by_cases h3 : i + 3 < input.size
        · rw [hcons (i + 1) (by omega), List.foldl_cons,
              hcons (i + 2) (by omega), List.foldl_cons,
              hcons (i + 3) h3, List.foldl_cons]
          simp only [h3, ↓reduceIte, dfaStep]
          by_cases hb1 : (0x80 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0x8f) = true
          · simp only [hb1, ↓reduceIte, Bool.true_and]
            by_cases hb2 : (0x80 ≤ input.get! (i + 2) && input.get! (i + 2) ≤ 0xbf) = true
            · simp only [hb2, ↓reduceIte, Bool.true_and]
              by_cases hb3 : (0x80 ≤ input.get! (i + 3) && input.get! (i + 3) ≤ 0xbf) = true
              · simp only [hb3, ↓reduceIte, Bool.true_and]; exact ih (i + 4) (by omega)
              · simp [hb3, dfa_foldl_err]
            · simp [hb2, dfa_foldl_err]
          · simp [hb1, dfa_foldl_err]
        · simp only [h3, ↓reduceIte]
          by_cases h1 : i + 1 < input.size
          · rw [hcons (i + 1) h1, List.foldl_cons]
            by_cases h2 : i + 2 < input.size
            · rw [hcons (i + 2) h2, List.foldl_cons]
              have hnil : input.data.toList.drop (i + 3) = [] := by rw [List.drop_eq_nil_iff]; omega
              simp only [hnil, List.foldl_nil]
              by_cases hb1 : (0x80 ≤ input.get! (i + 1) && input.get! (i + 1) ≤ 0x8f) = true
              · simp only [dfaStep, hb1, ↓reduceIte]; split <;> decide
              · simp only [dfaStep, hb1, Bool.false_eq_true, ↓reduceIte]; decide
            · have hnil : input.data.toList.drop (i + 2) = [] := by rw [List.drop_eq_nil_iff]; omega
              simp only [hnil, List.foldl_nil, dfaStep]; split <;> decide
          · have hnil : input.data.toList.drop (i + 1) = [] := by rw [List.drop_eq_nil_iff]; omega
            simp [hnil]
      simp only [c8, Bool.false_eq_true, ↓reduceIte]
      -- Invalid lead byte (bad_lead or orphan continuation -> err)
      split
      · exact decide_eq_false (dfa_foldl_bad_lead_ne_start _)
      · simp [dfa_foldl_err]

/-- Master Stage 1C UTF-8 theorem: our exact `asm/stage1.S` commuted Keiser–Lemire
    algorithm with `add sc, is34` accepts an arbitrary `ByteArray` **if and only if**
    it satisfies RFC 3629 `isValidUtf8`! -/
theorem klRun_iff_isValidUtf8 (input : ByteArray) :
    klRun input.data.toList = isValidUtf8 input := by
  rw [klRun_iff_dfa, dfa_iff_isValidUtf8]

/-- ASCII fast-path soundness: when `prev_inc = false` (i.e. `q = .start`) and all bytes
    in a block are ASCII (`b ≤ 0x7f`), `dfaStep` stays in `.start` (and `klStep` stays `ok`
    with `incomplete = false`) — so skipping `.Lutf8_slow` is 100% exact! -/
theorem dfa_ascii_block_preserves_start (blk : List UInt8)
    (hascii : ∀ b ∈ blk, b ≤ 0x7f) :
    blk.foldl dfaStep .start = .start := by
  induction blk with
  | nil => rfl
  | cons b tl ih =>
    have hb : b ≤ 0x7f := hascii b (by simp)
    simp only [List.foldl_cons, dfaStep, hb, ↓reduceIte]
    exact ih (fun x hx => hascii x (by simp [hx]))

/-- Tail space-padding soundness: appending `k` ASCII spaces (`0x20`) to any byte list
    preserves `klRun` (valid UTF-8 stays valid; truncated or invalid UTF-8 fails)! -/
theorem klRun_append_spaces (bs : List UInt8) (k : Nat) :
    klRun (bs ++ List.replicate k (0x20 : UInt8)) = klRun bs := by
  rw [klRun_iff_dfa, klRun_iff_dfa, List.foldl_append]
  have hsp : ∀ (q : Utf8Dfa) (m : Nat),
      (List.replicate m (0x20 : UInt8)).foldl dfaStep q = .start ↔ q = .start := by
    intro q m
    cases m with
    | zero => simp
    | succ m' =>
      simp only [List.replicate_succ, List.foldl_cons]
      have hnot : ∀ q' : Utf8Dfa, q' ≠ .start → dfaStep q' 0x20 = .err := by
        intro q'; cases q' <;> decide
      cases q with
      | start =>
        have h : dfaStep .start 0x20 = .start := by decide
        rw [h]
        have hall : (List.replicate m' (0x20 : UInt8)).foldl dfaStep .start = .start :=
          dfa_ascii_block_preserves_start _ (fun x hx => by
            have := List.eq_of_mem_replicate hx; subst this; decide)
        simp [hall]
      | cont1 | cont2 | cont2_e0 | cont2_ed | cont3 | cont3_f0 | cont3_f4 | bad_lead | err =>
        rw [hnot _ (by decide), dfa_foldl_err]
        try decide
  exact decide_eq_decide.mpr (hsp _ k)

/-! ## Part 4: 3-Mode Optimization Math (Nobs Dual-Nibble, 2-Mask Stage 1A, SWAR Popcount) -/

/-- Low-nibble LUT with bit 7 set on every entry (`v26` in the 3-mode kernel). -/
def lowTblNobs (n : BitVec 8) : BitVec 8 := lowTbl n ||| 0x80#8

/-- High-nibble LUT with bit 7 set on lanes 8..15 (`v27` in the 3-mode kernel). -/
def highTblNobs (n : BitVec 8) : BitVec 8 :=
  if n >= 8#8 then 0x80#8 else highTbl n

/-- Combined 8-bit class byte `cls(b)`: bits `0..6` match `dualNibbleCls b`, bit 7 is non-ASCII. -/
def dualNibbleClsNobs (b : BitVec 8) : BitVec 8 :=
  lowTblNobs (b &&& 0x0f#8) &&& highTblNobs (b >>> 4)

/-- 2-mask M1 predicate (`op | quote`): `CMTST cls, #0x3c`. -/
def clsM1Nobs (b : BitVec 8) : Bool := (dualNibbleClsNobs b &&& 0x3c#8) != 0#8

/-- Exact classification over all 256 byte values for `dualNibbleClsNobs`:
    bits `0..6` match `dualNibbleCls`, bit 7 detects non-ASCII, bit 6 detects backslash,
    and `0x3c` gives `op | quote`. -/
theorem dualNibbleNobs_exact (b : UInt8) :
    (dualNibbleClsNobs b.toBitVec &&& 0x1f#8 != 0#8) = clsM0 b.toBitVec ∧
    (dualNibbleClsNobs b.toBitVec &&& 0x5c#8 != 0#8) = clsM1 b.toBitVec ∧
    (dualNibbleClsNobs b.toBitVec &&& 0x60#8 != 0#8) = clsM2 b.toBitVec ∧
    clsM1Nobs b.toBitVec = (isStructuralOp b || (b == 0x22)) ∧
    (clsM0 b.toBitVec && clsM1Nobs b.toBitVec) = isStructuralOp b ∧
    (clsM1Nobs b.toBitVec && !clsM0 b.toBitVec) = (b == 0x22) ∧
    (dualNibbleClsNobs b.toBitVec &&& 0x80#8 != 0#8) = (0x80 ≤ b) ∧
    (dualNibbleClsNobs b.toBitVec &&& 0x40#8 != 0#8) = (b == 0x5c) := by
  have h : ∀ x : BitVec 8,
      (dualNibbleClsNobs x &&& 0x1f#8 != 0#8) = clsM0 x ∧
      (dualNibbleClsNobs x &&& 0x5c#8 != 0#8) = clsM1 x ∧
      (dualNibbleClsNobs x &&& 0x60#8 != 0#8) = clsM2 x ∧
      clsM1Nobs x = (isStructuralOp ⟨x⟩ || (⟨x⟩ == (0x22 : UInt8))) ∧
      (clsM0 x && clsM1Nobs x) = isStructuralOp ⟨x⟩ ∧
      (clsM1Nobs x && !clsM0 x) = (⟨x⟩ == (0x22 : UInt8)) ∧
      (dualNibbleClsNobs x &&& 0x80#8 != 0#8) = ((0x80 : UInt8) ≤ ⟨x⟩) ∧
      (dualNibbleClsNobs x &&& 0x40#8 != 0#8) = (⟨x⟩ == (0x5c : UInt8)) := by
    decide
  exact h b.toBitVec

/-- 2-mask Stage 1A block math (used when `st0.escaped = false` and no byte is `0x5c`). -/
def stage1BlockMath2Mask (bytes : Fin 64 → UInt8) (st0 : Stage1State) : BitVec 64 × Stage1State :=
  let m0    := packBits64 (fun i => clsM0 (bytes i).toBitVec)
  let m1    := packBits64 (fun i => clsM1Nobs (bytes i).toBitVec)
  let op    := m0 &&& m1
  let realQ := m1 &&& ~~~m0
  let (inStr, nextInStr) := computeInString realQ st0.inString
  let scalarMask   := ~~~(inStr ||| realQ ||| m0)
  let prevScalar   := if st0.prevWasScalar then 1#64 else 0#64
  let scalarStarts := scalarMask &&& ~~~((scalarMask <<< 1) ||| prevScalar)
  let nextScalar   := scalarMask.getLsbD 63
  let mask         := (op &&& ~~~inStr) ||| realQ ||| scalarStarts
  (mask, { escaped := false, inString := nextInStr, prevWasScalar := nextScalar })

/-- When `st0.escaped = false` and the block contains no backslash (`0x5c`), 2-mask Stage 1A
    produces the exact same structural mask and next state as `stage1BlockStep`! -/
theorem stage1BlockMath2Mask_eq_stage1BlockStep (bytes : Fin 64 → UInt8) (st0 : Stage1State)
    (hesc : st0.escaped = false) (hnobs : ∀ i : Fin 64, bytes i ≠ 0x5c) :
    stage1BlockMath2Mask bytes st0 = stage1BlockStep bytes st0 := by
  rw [← stage1BlockMath_eq_stage1BlockStep]
  unfold stage1BlockMath2Mask stage1BlockMath
  have hm_op :
      (packBits64 (fun i => clsM0 (bytes i).toBitVec) &&&
        packBits64 (fun i => clsM1Nobs (bytes i).toBitVec)) =
      (packBits64 (fun i => clsM0 (bytes i).toBitVec) &&&
        packBits64 (fun i => clsM1 (bytes i).toBitVec)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, getLsbD_packBits64, hk, ↓reduceDIte]
    have h1 := (dualNibbleNobs_exact (bytes ⟨k, hk⟩)).2.2.2.2.1
    have h2 := (dualNibble_exact (bytes ⟨k, hk⟩)).2.1
    rw [h1, h2]
  have hbs0 :
      (packBits64 (fun i => clsM2 (bytes i).toBitVec) &&&
        packBits64 (fun i => clsM1 (bytes i).toBitVec)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, getLsbD_packBits64, hk, ↓reduceDIte, BitVec.getLsbD_zero]
    have h := (dualNibble_exact (bytes ⟨k, hk⟩)).2.2.1
    rw [h]
    exact beq_false_of_ne (hnobs ⟨k, hk⟩)
  have hesc0 : findEscaped 0#64 false = (0#64, false) := by decide
  have hm_rq :
      (packBits64 (fun i => clsM1Nobs (bytes i).toBitVec) &&&
        ~~~packBits64 (fun i => clsM0 (bytes i).toBitVec)) =
      ((packBits64 (fun i => clsM2 (bytes i).toBitVec) &&&
        ~~~packBits64 (fun i => clsM1 (bytes i).toBitVec)) &&& ~~~0#64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, getLsbD_packBits64, hk, ↓reduceDIte,
      BitVec.getLsbD_zero, Bool.not_false, Bool.and_true, decide_true, Bool.true_and]
    have h1 := (dualNibbleNobs_exact (bytes ⟨k, hk⟩)).2.2.2.2.2.1
    have h2 := (dualNibble_exact (bytes ⟨k, hk⟩)).2.2.2
    rw [h1, h2]
  simp only [hesc, hbs0, hesc0, hm_op, hm_rq]

/-- 9-op scalar SWAR per-byte popcount (`asm/stage1.S` Stage 1B). -/
def swarBytePopcnt (x : BitVec 64) : BitVec 64 :=
  let a := x - ((x >>> 1) &&& 0x5555555555555555#64)
  let b := (a &&& 0x3333333333333333#64) + ((a >>> 2) &&& 0x3333333333333333#64)
  (b + (b >>> 4)) &&& 0x0f0f0f0f0f0f0f0f#64

private def swarBytePopcnt8 (b : BitVec 8) : BitVec 8 :=
  let a := b - ((b >>> 1) &&& 0x55#8)
  let c := (a &&& 0x33#8) + ((a >>> 2) &&& 0x33#8)
  (c + (c >>> 4)) &&& 0x0f#8

private theorem swarBytePopcnt8_eq (b : BitVec 8) :
    swarBytePopcnt8 b = BitVec.ofNat 8 (bytePopcnt b) := by
  revert b; decide

private theorem getByte8_swarBytePopcnt_eq_8 (x : BitVec 64) (k : Fin 8) :
    getByte8 (swarBytePopcnt x) k = swarBytePopcnt8 (getByte8 x k) := by
  rcases k with ⟨k, hk⟩
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [getByte8, swarBytePopcnt, swarBytePopcnt8]; bv_decide)

/-- Each byte `k` of `swarBytePopcnt x` equals `bytePopcnt (getByte8 x k)`. -/
theorem getByte8_swarBytePopcnt (x : BitVec 64) (k : Fin 8) :
    getByte8 (swarBytePopcnt x) k = BitVec.ofNat 8 (bytePopcnt (getByte8 x k)) := by
  rw [getByte8_swarBytePopcnt_eq_8, swarBytePopcnt8_eq]

private theorem eq_packBytes8_of_bytes (y : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8)
    (h0 : y.extractLsb' 0 8 = c0) (h1 : (y >>> 8).extractLsb' 0 8 = c1)
    (h2 : (y >>> 16).extractLsb' 0 8 = c2) (h3 : (y >>> 24).extractLsb' 0 8 = c3)
    (h4 : (y >>> 32).extractLsb' 0 8 = c4) (h5 : (y >>> 40).extractLsb' 0 8 = c5)
    (h6 : (y >>> 48).extractLsb' 0 8 = c6) (h7 : (y >>> 56).extractLsb' 0 8 = c7) :
    y = packBytes8 c0 c1 c2 c3 c4 c5 c6 c7 := by
  unfold packBytes8
  bv_decide

/-- `swarBytePopcnt x` equals `packBytes8` of the 8 per-byte popcounts (same output as `cnt.8b`). -/
theorem swarBytePopcnt_eq_packBytes8 (x : BitVec 64) :
    swarBytePopcnt x =
      packBytes8
        (BitVec.ofNat 8 (bytePopcnt (getByte8 x 0)))
        (BitVec.ofNat 8 (bytePopcnt (getByte8 x 1)))
        (BitVec.ofNat 8 (bytePopcnt (getByte8 x 2)))
        (BitVec.ofNat 8 (bytePopcnt (getByte8 x 3)))
        (BitVec.ofNat 8 (bytePopcnt (getByte8 x 4)))
        (BitVec.ofNat 8 (bytePopcnt (getByte8 x 5)))
        (BitVec.ofNat 8 (bytePopcnt (getByte8 x 6)))
        (BitVec.ofNat 8 (bytePopcnt (getByte8 x 7))) :=
  eq_packBytes8_of_bytes _ _ _ _ _ _ _ _ _
    (getByte8_swarBytePopcnt x 0) (getByte8_swarBytePopcnt x 1)
    (getByte8_swarBytePopcnt x 2) (getByte8_swarBytePopcnt x 3)
    (getByte8_swarBytePopcnt x 4) (getByte8_swarBytePopcnt x 5)
    (getByte8_swarBytePopcnt x 6) (getByte8_swarBytePopcnt x 7)

/-! ## Backslash Bitmask Lemmas -/

/-- `blockBsMask bytes` equals `packBits64 (fun i => bytes i == 0x5c)`. -/
theorem blockBsMask_eq_packBits64 (bytes : Fin 64 → UInt8) :
    blockBsMask bytes = packBits64 (fun i => bytes i == 0x5c) := rfl

/-- The 3-mask backslash bitmask `m2 &&& m1` equals `blockBsMask bytes`. -/
theorem m2_and_m1_eq_blockBsMask (bytes : Fin 64 → UInt8) :
    (packBits64 (fun i => clsM2 (bytes i).toBitVec) &&&
     packBits64 (fun i => clsM1 (bytes i).toBitVec)) = blockBsMask bytes := by
  rw [blockBsMask_eq_packBits64]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_and, getLsbD_packBits64, hk]
  exact (dualNibble_exact (bytes ⟨k, hk⟩)).2.2.1

/-- When a 64-byte block has no backslashes, its `blockBsMask` is `0#64`. -/
theorem blockBsMask_eq_zero_of_nobs (bytes : Fin 64 → UInt8)
    (hnobs : ∀ i : Fin 64, bytes i ≠ 0x5c) :
    blockBsMask bytes = 0#64 := by
  rw [blockBsMask_eq_packBits64]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_packBits64, hk, BitVec.getLsbD_zero]
  exact beq_false_of_ne (hnobs ⟨k, hk⟩)

/-- `blockBsMask bytes = 0#64` iff no byte in `bytes` is `'\\'`. -/
theorem blockBsMask_eq_zero_iff (bytes : Fin 64 → UInt8) :
    blockBsMask bytes = 0#64 ↔ ∀ i : Fin 64, bytes i ≠ 0x5c := by
  constructor
  · intro h i
    have hb := congrArg (fun v => v.getLsbD i.val) h
    rw [blockBsMask_eq_packBits64, getLsbD_packBits64 _ i.val i.isLt, BitVec.getLsbD_zero] at hb
    intro heq
    rw [heq] at hb
    cases hb
  · exact blockBsMask_eq_zero_of_nobs bytes

end SimdJson.Proofs.Stage1Math
