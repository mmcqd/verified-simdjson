import ProofLib.GenDecodes
import ProofLib.SepLogic.SymBlock.Tactic
import ProofLib.SepLogic.LoopTactics
import SimdJson.Proofs.Stage1Prog
import SimdJson.Proofs.Stage1Consts
import SimdJson.Proofs.Stage1Frame
import SimdJson.Generated.Stage1Labels

/-!
# Per-Block UTF-8 Validation of `_simdjson_stage1_lut`

Machine-code proof of `.Lprocess_block` nibble extraction + ASCII fast-path test
(`process_block` up to `stage1a_after_nibbles`) and of the commuted Keiser–Lemire slow path
`.Lutf8_slow` (`utf8_slow` up to `code_end`, branching back to `stage1a_after_nibbles`).

* `Utf8Inv bs v12 v13 x24` is the machine's UTF-8 carry state after consuming `bs`, with
  `utf8Inv_init`, `utf8Inv_final` and the block steps `utf8Inv_fast` / `utf8Inv_slow`.
* `utf8_block_spec` is the `SepWP` rule `process_block → stage1a_after_nibbles` covering both
  paths (code offsets are named by `Stage1Labels`).

The machine does not keep the true 3-byte lookbehind: whenever a block end is not
"incomplete" it resets the carry to the all-ASCII one, and the fast path skips the block.
`Utf8Inv` justifies this through the RFC 3629 DFA: "no error and not incomplete" is exactly
DFA state `.start`, from which the reset Keiser–Lemire state `{}` is an equally good witness.
-/

namespace SimdJson.Proofs.Utf8Asm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Spec SimdJson.Proofs.Stage1Math
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)

set_option linter.literalFetch false

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0x158 → 0x198, 0x5a0 → 0x6b4]

/-! ## Part 1: KL ↔ DFA simulation (local re-proof of a `private` fact of `Stage1Math`) -/

/-- One `klStep` simulates one `dfaStep` under `klMatchesDfa`. -/
theorem klStep_simulates_dfa (st : KlState) (q : Utf8Dfa) (b : UInt8)
    (h : klMatchesDfa st q) : klMatchesDfa (klStep st b) (dfaStep q b) := by
  obtain ⟨p3, p2, p1, ok⟩ := st
  generalize hq' : dfaStep q b = q'
  cases q <;> simp only [dfaStep] at hq' <;> (repeat' split at hq') <;> subst hq' <;>
    simp only [klMatchesDfa, klStep, utf8StepErr, utf8Sc, utf8Byte1A, utf8Tbl1Hi, utf8Tbl1Lo,
      utf8Tbl2Hi, utf8Incomplete] at h ⊢ <;>
    bv_decide

theorem klFold_matches (l : List UInt8) (st : KlState) (q : Utf8Dfa)
    (h : klMatchesDfa st q) : klMatchesDfa (l.foldl klStep st) (l.foldl dfaStep q) := by
  induction l generalizing st q with
  | nil => exact h
  | cons b tl ih => exact ih _ _ (klStep_simulates_dfa st q b h)

theorem dfa_foldl_err (l : List UInt8) : l.foldl dfaStep .err = .err := by
  induction l with
  | nil => rfl
  | cons _ tl ih => exact ih

/-! ## Part 2: Nat-indexed views of a 64-byte block and of the machine carry -/

/-- Byte lane `k` of a 128-bit vector, without the `Fin 16` bound. -/
def laneN (v : BitVec 128) (k : Nat) : BitVec 8 := (v >>> (k * 8)).truncate 8

theorem lane8_eq_laneN (v : BitVec 128) (i : Fin 16) : lane8 v i = laneN v i.val := rfl

/-- Byte `j` of the block (`0` outside it). -/
def bN (bytes : Fin 64 → UInt8) (j : Nat) : BitVec 8 :=
  if h : j < 64 then (bytes ⟨j, h⟩).toBitVec else 0#8

/-- The `A` summary of the byte before the block, as recovered from `x24` by
    `cmp x24, #0; mov w9, #2; csel w9, w24, w9, ne`. -/
def prevA (x24 : BitVec 64) : BitVec 8 := if x24 = 0#64 then 0x02#8 else x24.truncate 8

/-- High-nibble stream: positions `0..15` are the carried `v13`, `16 + j` is byte `j`. -/
def hiS (v13 : BitVec 128) (bytes : Fin 64 → UInt8) (k : Nat) : BitVec 8 :=
  if k < 16 then laneN v13 k else bN bytes (k - 16) >>> 4

/-- `A` stream: position `15` is the carried `A`, `16 + j` is `utf8Byte1A` of byte `j`. -/
def aS (x24 : BitVec 64) (bytes : Fin 64 → UInt8) (k : Nat) : BitVec 8 :=
  if k < 16 then prevA x24 else utf8Byte1A (bN bytes (k - 16))

/-- The error byte the slow path computes for byte `j` of the block. -/
def blockErr (v13 : BitVec 128) (x24 : BitVec 64) (bytes : Fin 64 → UInt8) (j : Nat) : BitVec 8 :=
  (aS x24 bytes (j + 15) &&& utf8Tbl2Hi (hiS v13 bytes (j + 16))) +
    ((if hiS v13 bytes (j + 14) > 13#8 then 0xff#8 else 0x00#8) |||
     (if hiS v13 bytes (j + 13) == 15#8 then 0xff#8 else 0x00#8))

/-- Byte stream seen by `klStep`: positions `13, 14, 15` are the lookbehind of `st`. -/
def bS (st : KlState) (bytes : Fin 64 → UInt8) (k : Nat) : BitVec 8 :=
  if k = 13 then st.p3 else if k = 14 then st.p2 else if k = 15 then st.p1 else bN bytes (k - 16)

theorem klFold_take (st : KlState) (bytes : Fin 64 → UInt8) (n : Nat) (hn : n ≤ 64) :
    ((List.ofFn bytes).take n).foldl klStep st =
      { p3 := bS st bytes (n + 13), p2 := bS st bytes (n + 14), p1 := bS st bytes (n + 15),
        ok := st.ok && (List.range n).all (fun j =>
          utf8StepErr (bS st bytes (j + 13)) (bS st bytes (j + 14)) (bS st bytes (j + 15))
            (bS st bytes (j + 16)) == 0#8) } := by
  induction n with
  | zero => cases st; simp [bS]
  | succ n ih =>
    have hlt : n < 64 := by omega
    have hget : (List.ofFn bytes)[n]? = some (bytes ⟨n, hlt⟩) := by
      simp only [List.getElem?_ofFn, hlt, ↓reduceDIte]
    rw [List.take_add_one, hget, Option.toList_some, List.foldl_append, ih (by omega)]
    have e16 : bS st bytes (n + 16) = (bytes ⟨n, hlt⟩).toBitVec := by
      simp [bS, bN, hlt]
    simp only [List.foldl_cons, List.foldl_nil, klStep, List.range_succ, List.all_append,
      List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc, e16,
      show n + 1 + 13 = n + 14 from rfl, show n + 1 + 14 = n + 15 from rfl,
      show n + 1 + 15 = n + 16 from rfl]

theorem klFold_block (st : KlState) (bytes : Fin 64 → UInt8) :
    (List.ofFn bytes).foldl klStep st =
      { p3 := bN bytes 61, p2 := bN bytes 62, p1 := bN bytes 63,
        ok := st.ok && (List.range 64).all (fun j =>
          utf8StepErr (bS st bytes (j + 13)) (bS st bytes (j + 14)) (bS st bytes (j + 15))
            (bS st bytes (j + 16)) == 0#8) } := by
  have h := klFold_take st bytes 64 (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  simp [bS]

/-- The machine carry `(v13, x24)` presents the lookbehind of `st` to the slow path. -/
def CarryEnc (st : KlState) (v13 : BitVec 128) (x24 : BitVec 64) : Prop :=
  laneN v13 13 = st.p3 >>> 4 ∧ laneN v13 14 = st.p2 >>> 4 ∧ laneN v13 15 = st.p1 >>> 4 ∧
    prevA x24 = utf8Byte1A st.p1

theorem blockErr_eq (st : KlState) (v13 : BitVec 128) (x24 : BitVec 64)
    (bytes : Fin 64 → UInt8) (hc : CarryEnc st v13 x24) (j : Nat) :
    blockErr v13 x24 bytes j =
      utf8StepErr (bS st bytes (j + 13)) (bS st bytes (j + 14)) (bS st bytes (j + 15))
        (bS st bytes (j + 16)) := by
  obtain ⟨h13, h14, h15, hA⟩ := hc
  have hh : ∀ k, 13 ≤ k → hiS v13 bytes k = bS st bytes k >>> 4 := by
    intro k hk
    unfold hiS bS
    by_cases e13 : k = 13
    · subst e13; simpa using h13
    by_cases e14 : k = 14
    · subst e14; simpa using h14
    by_cases e15 : k = 15
    · subst e15; simpa using h15
    have : ¬ k < 16 := by omega
    simp [e13, e14, e15, this]
  have ha : ∀ k, 15 ≤ k → aS x24 bytes k = utf8Byte1A (bS st bytes k) := by
    intro k hk
    unfold aS bS
    by_cases e15 : k = 15
    · subst e15; simpa using hA
    have : ¬ k < 16 := by omega
    have e13 : k ≠ 13 := by omega
    have e14 : k ≠ 14 := by omega
    simp [e13, e14, e15, this]
  simp only [blockErr, utf8StepErr, utf8Sc]
  rw [ha _ (by omega), hh _ (by omega), hh _ (by omega), hh _ (by omega)]

/-! ## Part 3: The UTF-8 carry invariant -/

/-- How an `ok` Keiser–Lemire state `st` is stored in `(v13, x24)`: either the block end was
    not "incomplete" and the carry is the all-ASCII reset, or the last three high nibbles are
    in lanes `13..15` of `v13` and `x24 = 0x800 | A(p1)`. -/
def CarryOf (st : KlState) (v13 : BitVec 128) (x24 : BitVec 64) : Prop :=
  (utf8Incomplete st.p3 st.p2 st.p1 = false ∧ x24 = 0#64 ∧ v13 = 0#128) ∨
  (utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    x24 = 0x800#64 ||| (utf8Byte1A st.p1).zeroExtend 64 ∧
    laneN v13 13 = st.p3 >>> 4 ∧ laneN v13 14 = st.p2 >>> 4 ∧ laneN v13 15 = st.p1 >>> 4)

/-- The machine's UTF-8 carry state (`v12` = accumulated error, `v13` = previous high nibbles,
    `x24` = previous-incomplete marker and `A` byte) after consuming `bs`. -/
def Utf8Inv (bs : List UInt8) (v12 v13 : BitVec 128) (x24 : BitVec 64) : Prop :=
  ∃ st : KlState, klMatchesDfa st (bs.foldl dfaStep .start) ∧
    (st.ok = false → v12 ≠ 0#128) ∧
    (st.ok = true → v12 = 0#128 ∧ CarryOf st v13 x24)

theorem utf8Inv_init : Utf8Inv [] 0#128 0#128 0#64 := by
  refine ⟨{}, ?_, fun h => absurd h (by decide), fun _ => ⟨rfl, Or.inl ⟨by decide, rfl, rfl⟩⟩⟩
  exact ⟨rfl, by decide, by decide, by decide, by decide⟩

private theorem matches_ok_false {st : KlState} {q : Utf8Dfa} (h : klMatchesDfa st q)
    (hok : st.ok = false) : q = .err := by
  cases q <;> first | rfl | (simp only [klMatchesDfa] at h; rw [hok] at h; exact absurd h.1 (by decide))

private theorem matches_ok_complete {st : KlState} {q : Utf8Dfa} (h : klMatchesDfa st q)
    (hok : st.ok = true) (hinc : utf8Incomplete st.p3 st.p2 st.p1 = false) : q = .start := by
  cases q <;> first
    | rfl
    | (simp only [klMatchesDfa] at h; rw [hok] at h; exact absurd h (by decide))
    | (simp only [klMatchesDfa] at h; rw [hinc] at h; exact absurd h.2.1 (by decide))

private theorem matches_incomplete {st : KlState} {q : Utf8Dfa} (h : klMatchesDfa st q)
    (hinc : utf8Incomplete st.p3 st.p2 st.p1 = true) : q ≠ .start := by
  rintro rfl
  simp only [klMatchesDfa] at h
  rw [hinc] at h
  exact absurd h.2.1 (by decide)

theorem utf8Inv_final {bs : List UInt8} {v12 v13 : BitVec 128} {x24 : BitVec 64}
    (h : Utf8Inv bs v12 v13 x24) :
    (v12 ≠ 0#128 ∨ x24 ≠ 0#64) ↔ klRun bs = false := by
  obtain ⟨st, hm, hbad, hgood⟩ := h
  rw [klRun_iff_dfa]
  cases hok : st.ok with
  | false =>
    have hq := matches_ok_false hm hok
    rw [hq]
    exact ⟨fun _ => by decide, fun _ => Or.inl (hbad hok)⟩
  | true =>
    obtain ⟨h12, hc⟩ := hgood hok
    rcases hc with ⟨hinc, hx, _⟩ | ⟨hinc, hx, _⟩
    · have hq := matches_ok_complete hm hok hinc
      rw [hq, h12, hx]
      simp
    · have hq := matches_incomplete hm hinc
      have hx' : x24 ≠ 0#64 := by rw [hx]; bv_decide
      exact ⟨fun _ => by simp [hq], fun _ => Or.inr hx'⟩

/-- **Fast path.** If the whole block is ASCII and `x24` has none of the `0x08…08` bits, the
    machine skips the block and the carry is unchanged. -/
theorem utf8Inv_fast {bs : List UInt8} {v12 v13 : BitVec 128} {x24 : BitVec 64}
    (bytes : Fin 64 → UInt8) (h : Utf8Inv bs v12 v13 x24)
    (hascii : ∀ j, bytes j ≤ 0x7f) (hx : x24 &&& 0x0808080808080808#64 = 0#64) :
    Utf8Inv (bs ++ List.ofFn bytes) v12 v13 x24 := by
  obtain ⟨st, hm, hbad, hgood⟩ := h
  cases hok : st.ok with
  | false =>
    have hq := matches_ok_false hm hok
    refine ⟨st, ?_, hbad, fun h => absurd h (by simp [hok])⟩
    rw [List.foldl_append, hq, dfa_foldl_err]
    exact hok
  | true =>
    obtain ⟨h12, hc⟩ := hgood hok
    rcases hc with ⟨hinc, hx0, hv⟩ | ⟨_, hxb, _⟩
    · have hq := matches_ok_complete hm hok hinc
      refine ⟨{}, ?_, fun h => absurd h (by decide), fun _ => ⟨h12, Or.inl ⟨by decide, hx0, hv⟩⟩⟩
      rw [List.foldl_append, hq, dfa_ascii_block_preserves_start _ (by
        intro b hb
        obtain ⟨j, rfl⟩ := (List.mem_ofFn).mp hb
        exact hascii j)]
      exact ⟨rfl, by decide, by decide, by decide, by decide⟩
    · exfalso
      rw [hxb] at hx
      bv_decide

/-- **Slow path.** `E` is the OR of the block's error vectors, `hi3` the high nibbles of its
    last chunk. -/
theorem utf8Inv_slow {bs : List UInt8} {v12 v13 : BitVec 128} {x24 : BitVec 64}
    (bytes : Fin 64 → UInt8) (E hi3 : BitVec 128) (h : Utf8Inv bs v12 v13 x24)
    (hE : E = 0#128 ↔ ∀ j, j < 64 → blockErr v13 x24 bytes j = 0#8)
    (h13 : laneN hi3 13 = bN bytes 61 >>> 4) (h14 : laneN hi3 14 = bN bytes 62 >>> 4)
    (h15 : laneN hi3 15 = bN bytes 63 >>> 4) :
    Utf8Inv (bs ++ List.ofFn bytes) (v12 ||| E)
      (if utf8Incomplete (bN bytes 61) (bN bytes 62) (bN bytes 63) then hi3 else 0#128)
      (if utf8Incomplete (bN bytes 61) (bN bytes 62) (bN bytes 63)
        then 0x800#64 ||| (utf8Byte1A (bN bytes 63)).zeroExtend 64 else 0#64) := by
  obtain ⟨st, hm, hbad, hgood⟩ := h
  cases hok : st.ok with
  | false =>
    have hq := matches_ok_false hm hok
    refine ⟨st, ?_, fun _ => ?_, fun h => absurd h (by simp [hok])⟩
    · rw [List.foldl_append, hq, dfa_foldl_err]
      exact hok
    · have := hbad hok
      bv_decide
  | true =>
    obtain ⟨h12, hc⟩ := hgood hok
    -- the state the machine effectively resumes from
    obtain ⟨stm, hmm, hokm, henc⟩ : ∃ stm : KlState,
        klMatchesDfa stm (bs.foldl dfaStep .start) ∧ stm.ok = true ∧ CarryEnc stm v13 x24 := by
      rcases hc with ⟨hinc, hx0, hv⟩ | ⟨_, hxb, c13, c14, c15⟩
      · have hq := matches_ok_complete hm hok hinc
        refine ⟨{}, ?_, rfl, ?_⟩
        · rw [hq]; exact ⟨rfl, by decide, by decide, by decide, by decide⟩
        · subst hx0 hv; exact ⟨by decide, by decide, by decide, by decide⟩
      · refine ⟨st, hm, hok, c13, c14, c15, ?_⟩
        rw [hxb]
        unfold prevA
        generalize utf8Byte1A st.p1 = a
        have hne : (0x800#64 ||| BitVec.zeroExtend 64 a) ≠ 0#64 := by bv_decide
        simp only [hne, ↓reduceIte]
        bv_decide
    have hfold := klFold_block stm bytes
    have hm' := klFold_matches (List.ofFn bytes) stm _ hmm
    rw [← List.foldl_append] at hm'
    have hall : (List.range 64).all (fun j =>
          utf8StepErr (bS stm bytes (j + 13)) (bS stm bytes (j + 14)) (bS stm bytes (j + 15))
            (bS stm bytes (j + 16)) == 0#8) = true ↔ E = 0#128 := by
      rw [hE, List.all_eq_true]
      constructor
      · intro hA j hj
        rw [blockErr_eq stm v13 x24 bytes henc j]
        exact eq_of_beq (hA j (List.mem_range.mpr hj))
      · intro hB j hj
        rw [← blockErr_eq stm v13 x24 bytes henc j, hB j (List.mem_range.mp hj)]
        rfl
    refine ⟨_, hm', ?_, ?_⟩
    · rw [hfold, hokm]
      intro hf
      have hE' : E ≠ 0#128 := fun hz => by
        rw [hall.mpr hz] at hf
        simp at hf
      bv_decide
    · rw [hfold, hokm]
      intro ht
      have hE' : E = 0#128 := hall.mp (by simpa using ht)
      refine ⟨by rw [h12, hE']; rfl, ?_⟩
      cases hinc : utf8Incomplete (bN bytes 61) (bN bytes 62) (bN bytes 63) with
      | false => exact Or.inl ⟨hinc, by simp, by simp⟩
      | true => exact Or.inr ⟨hinc, by simp, by simpa using h13, by simpa using h14, by simpa using h15⟩

/-! ## Part 4: Vector layer — lanes of the slow path's error vectors -/

theorem eq_zero_iff_lanes (v : BitVec 128) : v = 0#128 ↔ ∀ i : Fin 16, lane8 v i = 0#8 := by
  constructor
  · rintro rfl i; simp [lane8]
  · intro h
    exact eq_of_lane8_eq (fun i => by rw [h i]; simp [lane8])

private theorem tbl1Hi_lanes : ∀ k, (h : k < 16) →
    lane8 utf8Tbl1HiVec ⟨k, h⟩ = utf8Tbl1Hi (BitVec.ofNat 8 k) := by decide

private theorem tbl1Lo_lanes : ∀ k, (h : k < 16) →
    lane8 utf8Tbl1LoVec ⟨k, h⟩ = utf8Tbl1Lo (BitVec.ofNat 8 k) := by decide

private theorem tbl2Hi_lanes : ∀ k, (h : k < 16) →
    lane8 utf8Tbl2HiVec ⟨k, h⟩ = utf8Tbl2Hi (BitVec.ofNat 8 k) := by decide

theorem lane8_tbl1Hi (v : BitVec 128) (i : Fin 16) :
    lane8 (tbl16 utf8Tbl1HiVec v) i = utf8Tbl1Hi (lane8 v i) := by
  rw [lane8_tbl16]
  generalize lane8 v i = x
  split
  · rename_i h
    rw [tbl1Hi_lanes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rename_i h
    have h' : ¬ x < 16#8 := by simpa [BitVec.lt_def] using h
    simp only [utf8Tbl1Hi]
    bv_decide

theorem lane8_tbl1Lo (v : BitVec 128) (i : Fin 16) :
    lane8 (tbl16 utf8Tbl1LoVec v) i = utf8Tbl1Lo (lane8 v i) := by
  rw [lane8_tbl16]
  generalize lane8 v i = x
  split
  · rename_i h
    rw [tbl1Lo_lanes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rename_i h
    have h' : ¬ x < 16#8 := by simpa [BitVec.lt_def] using h
    simp only [utf8Tbl1Lo]
    bv_decide

theorem lane8_tbl2Hi (v : BitVec 128) (i : Fin 16) :
    lane8 (tbl16 utf8Tbl2HiVec v) i = utf8Tbl2Hi (lane8 v i) := by
  rw [lane8_tbl16]
  generalize lane8 v i = x
  split
  · rename_i h
    rw [tbl2Hi_lanes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rename_i h
    have h' : ¬ x < 16#8 := by simpa [BitVec.lt_def] using h
    simp only [utf8Tbl2Hi]
    bv_decide

theorem lane8_ext16_cat (a b : BitVec 128) (imm : BitVec 4) (i : Fin 16) :
    lane8 (ext16 a b imm) i =
      if i.val + imm.toNat < 16 then laneN a (i.val + imm.toNat)
      else laneN b (i.val + imm.toNat - 16) := by
  rw [lane8_ext16]
  by_cases h : i.val + imm.toNat < 16 <;> simp [h, lane8_eq_laneN]

/-- High nibbles of a chunk (`ushr v, v, #4`). -/
def hiV (a : BitVec 128) : BitVec 128 := ushr16_4 a

/-- `A` bytes of a chunk: `tbl(v8, hi) & tbl(v9, lo)`. -/
def aV (a : BitVec 128) : BitVec 128 :=
  tbl16 utf8Tbl1HiVec (ushr16_4 a) &&& tbl16 utf8Tbl1LoVec (a &&& splat8 0x0f#8)

/-- Error vector of one chunk, from the `A` bytes and high nibbles of the previous and the
    current chunk. -/
def errVec (aPrev aCur hPrev hCur : BitVec 128) : BitVec 128 :=
  add16 (ext16 aPrev aCur 15#4 &&& tbl16 utf8Tbl2HiVec hCur)
    (cmhi16 (ext16 hPrev hCur 14#4) (splat8 0x0d#8) |||
      cmeq16 (ext16 hPrev hCur 13#4) (splat8 0x0f#8))

theorem errVec_lane (SA SH : Nat → BitVec 8) (o : Nat) (aPrev aCur hPrev hCur : BitVec 128)
    (ha15 : laneN aPrev 15 = SA (o + 15))
    (haC : ∀ k, k < 16 → laneN aCur k = SA (o + 16 + k))
    (hhP : ∀ k, 13 ≤ k → k < 16 → laneN hPrev k = SH (o + k))
    (hhC : ∀ k, k < 16 → laneN hCur k = SH (o + 16 + k)) (i : Fin 16) :
    lane8 (errVec aPrev aCur hPrev hCur) i =
      (SA (o + i.val + 15) &&& utf8Tbl2Hi (SH (o + i.val + 16))) +
        ((if SH (o + i.val + 14) > 13#8 then 0xff#8 else 0x00#8) |||
         (if SH (o + i.val + 13) == 15#8 then 0xff#8 else 0x00#8)) := by
  have hi := i.isLt
  have e15 : lane8 (ext16 aPrev aCur 15#4) i = SA (o + i.val + 15) := by
    rw [lane8_ext16_cat, show (15#4).toNat = 15 from rfl]
    by_cases h : i.val + 15 < 16
    · have h0 : i.val = 0 := by omega
      simp only [h0]
      exact ha15
    · simp only [h, ↓reduceIte]
      rw [haC _ (by omega)]
      congr 1; omega
  have e14 : lane8 (ext16 hPrev hCur 14#4) i = SH (o + i.val + 14) := by
    rw [lane8_ext16_cat, show (14#4).toNat = 14 from rfl]
    by_cases h : i.val + 14 < 16
    · simp only [h, ↓reduceIte]
      rw [hhP _ (by omega) h]
      congr 1
    · simp only [h, ↓reduceIte]
      rw [hhC _ (by omega)]
      congr 1; omega
  have e13 : lane8 (ext16 hPrev hCur 13#4) i = SH (o + i.val + 13) := by
    rw [lane8_ext16_cat, show (13#4).toNat = 13 from rfl]
    by_cases h : i.val + 13 < 16
    · simp only [h, ↓reduceIte]
      rw [hhP _ (by omega) h]
      congr 1
    · simp only [h, ↓reduceIte]
      rw [hhC _ (by omega)]
      congr 1; omega
  have ec : lane8 hCur i = SH (o + i.val + 16) := by
    rw [lane8_eq_laneN, hhC _ hi]
    congr 1; omega
  simp only [errVec, lane8_add16, lane8_and, lane8_or, lane8_cmhi16, lane8_cmeq16, lane8_splat8,
    lane8_tbl2Hi, e15, e14, e13, ec]
  generalize SH (o + i.val + 14) = x
  generalize SH (o + i.val + 13) = y
  generalize SA _ &&& utf8Tbl2Hi _ = z
  bv_decide

theorem laneN_hiV (bytes : Fin 64 → UInt8) (v13 : BitVec 128) (a : BitVec 128) (o : Nat)
    (h : ∀ i : Fin 16, lane8 a i = bN bytes (o + i.val)) (k : Nat) (hk : k < 16) :
    laneN (hiV a) k = hiS v13 bytes (o + 16 + k) := by
  have := lane8_ushr16_4 a ⟨k, hk⟩
  rw [h] at this
  have hlt : ¬ o + 16 + k < 16 := by omega
  rw [← lane8_eq_laneN (hiV a) ⟨k, hk⟩, hiV, this, hiS]
  simp only [hlt, ↓reduceIte]
  congr 2; omega

theorem laneN_aV (bytes : Fin 64 → UInt8) (x24 : BitVec 64) (a : BitVec 128) (o : Nat)
    (h : ∀ i : Fin 16, lane8 a i = bN bytes (o + i.val)) (k : Nat) (hk : k < 16) :
    laneN (aV a) k = aS x24 bytes (o + 16 + k) := by
  have hlt : ¬ o + 16 + k < 16 := by omega
  rw [← lane8_eq_laneN (aV a) ⟨k, hk⟩, aV, lane8_and, lane8_tbl1Hi, lane8_tbl1Lo, lane8_ushr16_4,
    lane8_and, lane8_splat8, h, aS]
  simp only [hlt, ↓reduceIte, utf8Byte1A]
  rw [show o + 16 + k - 16 = o + k by omega]

/-- The OR of the four chunk error vectors, exactly as `.Lutf8_slow` associates it. `pv` is
    the vector whose lane 15 holds the carried `A` byte. -/
def slowErr (pv a0 a1 a2 a3 v13 : BitVec 128) : BitVec 128 :=
  (errVec pv (aV a0) v13 (hiV a0) ||| errVec (aV a0) (aV a1) (hiV a0) (hiV a1)) |||
    (errVec (aV a1) (aV a2) (hiV a1) (hiV a2) ||| errVec (aV a2) (aV a3) (hiV a2) (hiV a3))

theorem slowErr_zero_iff (bytes : Fin 64 → UInt8) (pv a0 a1 a2 a3 v13 : BitVec 128)
    (x24 : BitVec 64)
    (h0 : ∀ i : Fin 16, lane8 a0 i = bN bytes (0 + i.val))
    (h1 : ∀ i : Fin 16, lane8 a1 i = bN bytes (16 + i.val))
    (h2 : ∀ i : Fin 16, lane8 a2 i = bN bytes (32 + i.val))
    (h3 : ∀ i : Fin 16, lane8 a3 i = bN bytes (48 + i.val))
    (hp : laneN pv 15 = prevA x24) :
    slowErr pv a0 a1 a2 a3 v13 = 0#128 ↔ ∀ j, j < 64 → blockErr v13 x24 bytes j = 0#8 := by
  have A0 := laneN_aV bytes x24 a0 0 h0
  have A1 := laneN_aV bytes x24 a1 16 h1
  have A2 := laneN_aV bytes x24 a2 32 h2
  have A3 := laneN_aV bytes x24 a3 48 h3
  have H0 := laneN_hiV bytes v13 a0 0 h0
  have H1 := laneN_hiV bytes v13 a1 16 h1
  have H2 := laneN_hiV bytes v13 a2 32 h2
  have H3 := laneN_hiV bytes v13 a3 48 h3
  have E0 : ∀ i : Fin 16, lane8 (errVec pv (aV a0) v13 (hiV a0)) i =
      blockErr v13 x24 bytes (0 + i.val) := fun i =>
    errVec_lane (aS x24 bytes) (hiS v13 bytes) 0 _ _ _ _ (by rw [hp]; rfl) A0
      (fun k _ hk => by simp [hiS, hk]) H0 i
  have E1 : ∀ i : Fin 16, lane8 (errVec (aV a0) (aV a1) (hiV a0) (hiV a1)) i =
      blockErr v13 x24 bytes (16 + i.val) := fun i =>
    errVec_lane (aS x24 bytes) (hiS v13 bytes) 16 _ _ _ _ (A0 15 (by omega)) A1
      (fun k _ hk => H0 k hk) H1 i
  have E2 : ∀ i : Fin 16, lane8 (errVec (aV a1) (aV a2) (hiV a1) (hiV a2)) i =
      blockErr v13 x24 bytes (32 + i.val) := fun i =>
    errVec_lane (aS x24 bytes) (hiS v13 bytes) 32 _ _ _ _ (A1 15 (by omega)) A2
      (fun k _ hk => H1 k hk) H2 i
  have E3 : ∀ i : Fin 16, lane8 (errVec (aV a2) (aV a3) (hiV a2) (hiV a3)) i =
      blockErr v13 x24 bytes (48 + i.val) := fun i =>
    errVec_lane (aS x24 bytes) (hiS v13 bytes) 48 _ _ _ _ (A2 15 (by omega)) A3
      (fun k _ hk => H2 k hk) H3 i
  unfold slowErr
  simp only [BitVec.or_eq_zero_iff, eq_zero_iff_lanes, E0, E1, E2, E3]
  constructor
  · rintro ⟨⟨z0, z1⟩, z2, z3⟩ j hj
    have hd : j / 16 = 0 ∨ j / 16 = 1 ∨ j / 16 = 2 ∨ j / 16 = 3 := by omega
    rcases hd with hd | hd | hd | hd
    · have := z0 ⟨j % 16, by omega⟩
      rwa [show 0 + j % 16 = j by omega] at this
    · have := z1 ⟨j % 16, by omega⟩
      rwa [show 16 + j % 16 = j by omega] at this
    · have := z2 ⟨j % 16, by omega⟩
      rwa [show 32 + j % 16 = j by omega] at this
    · have := z3 ⟨j % 16, by omega⟩
      rwa [show 48 + j % 16 = j by omega] at this
  · intro h
    exact ⟨⟨fun i => h _ (by omega), fun i => h _ (by omega)⟩,
      fun i => h _ (by omega), fun i => h _ (by omega)⟩

/-- The ASCII fast-path test, as computed at the end of `.Lprocess_block`. -/
theorem fast_cond (bytes : Fin 64 → UInt8) (a0 a1 a2 a3 : BitVec 128) (x24 : BitVec 64)
    (h0 : ∀ i : Fin 16, lane8 a0 i = bN bytes (0 + i.val))
    (h1 : ∀ i : Fin 16, lane8 a1 i = bN bytes (16 + i.val))
    (h2 : ∀ i : Fin 16, lane8 a2 i = bN bytes (32 + i.val))
    (h3 : ∀ i : Fin 16, lane8 a3 i = bN bytes (48 + i.val))
    (hz : (lane64 ((hiV a0 ||| hiV a1) ||| (hiV a2 ||| hiV a3)) 0 |||
        lane64 ((hiV a0 ||| hiV a1) ||| (hiV a2 ||| hiV a3)) 1 ||| x24) &&&
          0x0808080808080808#64 = 0#64) :
    (∀ j, bytes j ≤ 0x7f) ∧ x24 &&& 0x0808080808080808#64 = 0#64 := by
  have conv : ∀ n (hn : n < 64), bN bytes n &&& 0x80#8 = 0#8 → bytes ⟨n, hn⟩ ≤ 0x7f := by
    intro n hn hb
    simp only [bN, hn, ↓reduceDIte] at hb
    clear hz h0 h1 h2 h3
    generalize bytes ⟨n, hn⟩ = b at hb ⊢
    bv_decide
  have key : ∀ (a : BitVec 128) (o : Nat), (∀ i : Fin 16, lane8 a i = bN bytes (o + i.val)) →
      hiV a &&& splat8 0x08#8 = 0#128 → ∀ i : Fin 16, bN bytes (o + i.val) &&& 0x80#8 = 0#8 := by
    intro a o h hv i
    have := (eq_zero_iff_lanes _).mp hv i
    rw [lane8_and, lane8_splat8, hiV, lane8_ushr16_4, h] at this
    bv_decide
  have hsplit : ∀ A B C D : BitVec 128,
      (lane64 ((A ||| B) ||| (C ||| D)) 0 ||| lane64 ((A ||| B) ||| (C ||| D)) 1 ||| x24) &&&
          0x0808080808080808#64 = 0#64 →
      A &&& splat8 0x08#8 = 0#128 ∧ B &&& splat8 0x08#8 = 0#128 ∧
      C &&& splat8 0x08#8 = 0#128 ∧ D &&& splat8 0x08#8 = 0#128 ∧
      x24 &&& 0x0808080808080808#64 = 0#64 := by
    intro A B C D hz
    simp only [lane64, splat8, Fin.val_zero, Fin.val_one, Nat.reduceMul] at hz ⊢
    bv_decide
  obtain ⟨hA, hB, hC, hD, hx⟩ := hsplit _ _ _ _ hz
  refine ⟨fun j => ?_, hx⟩
  obtain ⟨j, hj⟩ := j
  have hd : j / 16 = 0 ∨ j / 16 = 1 ∨ j / 16 = 2 ∨ j / 16 = 3 := by omega
  rcases hd with hd | hd | hd | hd
  · have := key a0 0 h0 hA ⟨j % 16, by omega⟩
    rw [show 0 + j % 16 = j by omega] at this
    exact conv j hj this
  · have := key a1 16 h1 hB ⟨j % 16, by omega⟩
    rw [show 16 + j % 16 = j by omega] at this
    exact conv j hj this
  · have := key a2 32 h2 hC ⟨j % 16, by omega⟩
    rw [show 32 + j % 16 = j by omega] at this
    exact conv j hj this
  · have := key a3 48 h3 hD ⟨j % 16, by omega⟩
    rw [show 48 + j % 16 = j by omega] at this
    exact conv j hj this

/-! ## Part 5: Symbolic execution -/

theorem state_setPC_self {s : State} {p : BitVec 64} (h : s.pc = p) : s = s.setPC p := by
  subst h; cases s; rfl

theorem n_and16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 0#2 rm 0b00011#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (a &&& b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_and16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_orr16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 2#2 rm 0b00011#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (a ||| b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_orr16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_cmeq16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true true 0#2 rm 0b10001#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (cmeq16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_cmeq16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_cmhi16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true true 0#2 rm 0b00110#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (cmhi16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_cmhi16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_add16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 0#2 rm 0b10000#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (add16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_add16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_tbl16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdTbl true rm 0#2 false rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (tbl16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_tbl16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_ext16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {imm4 : BitVec 4} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdExt true rm imm4 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (ext16 a b imm4)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_ext16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_ushr16_4
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdImmShift true true 0b0001#4 0b100#3 0b00000#5 rn rd))
    (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (ushr16_4 a)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hk
  refine step_ushr16_4 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_insB15
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128} {x : BitVec 64}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup true false 0b11111#5 0b0011#4 rn rd))
    (hr : (rn == 31#5) = false) (hd : s.readVReg128 rd = a) (hx : s.readReg64 (.gpr rn) = x) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (setLane8_15 a (x.truncate 8))).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rn = .gpr rn := by simp [Reg.fromZRBits, hr]
  subst hd hx hk
  refine step_insB15 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

theorem n_dup2d
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {x : BitVec 64}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup true false 0b01000#5 0b0001#4 rn rd))
    (hr : (rn == 31#5) = false) (hx : s.readReg64 (.gpr rn) = x) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (x ++ x)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rn = .gpr rn := by simp [Reg.fromZRBits, hr]
  subst hx hk
  refine step_dup2d (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

theorem n_fmovXD
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.fmovGprVec true 1#2 0#2 6#3 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) (lane64 a 0)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_fmovXD (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

theorem n_umovD1
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup true false 0b11000#5 0b0111#4 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) (lane64 a 1)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_umovD1 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

theorem n_umovB15
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup false false 0b11111#5 0b0111#4 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) ((lane8 a 15).zeroExtend 64)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_umovB15 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

theorem n_umovS3
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup false false 0b11100#5 0b0111#4 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) ((lane32 a 3).zeroExtend 64)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_umovS3 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

/-! The `nstep*` tactics take the current and the next program counter, both spelled
`(base + 0x…#64)`; the fetch fact for the current instruction is found by `assumption`. -/

/-- One register-only NEON instruction with two vector sources. -/
syntax "nstep2 " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstep2 $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption)
        (by wp_norm_lhs) (by wp_norm_lhs) (by decide) ?_)

/-- One register-only NEON instruction with one vector source. -/
syntax "nstep1 " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstep1 $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption)
        (by wp_norm_lhs) (by decide) ?_)

/-- A NEON ↔ GPR move: one `Reg.fromZRBits` side condition and one source. -/
syntax "nstepR " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstepR $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption) rfl
        (by wp_norm_lhs) (by decide) ?_)

/-- `ins vd.b[15], wn`: one GPR source and the old destination vector. -/
syntax "nstepI " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstepI $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption) rfl
        (by wp_norm_lhs) (by wp_norm_lhs) (by decide) ?_)

/-! ### Register frame -/

/-- GPRs the UTF-8 block never writes (`x9 .. x17` are scratch, `x24` is the carry). -/
def utf8KeptGprs : List Reg :=
  [.x0, .x1, .x2, .x18, .x19, .x20, .x21, .x22, .x23, .x25, .x26, .x27, .x28, .x29, .x30]

/-- SIMD registers the UTF-8 block never writes. -/
def utf8KeptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 14#5, 15#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- Frame of the UTF-8 block: `sp`, `utf8KeptGprs` and `utf8KeptVregs` are unchanged. -/
def Utf8Frame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq utf8KeptGprs s sf ∧ VregsEq utf8KeptVregs s sf

theorem fast_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.process_block) (hrun : s.status = .Running)
    (hz : (lane64 (ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5) |||
          (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 0 |||
        lane64 (ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5) |||
          (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 1 ||| s.readReg64 (Reg.gpr 24#5)) &&& 578721382704613384#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.stage1a_after_nibbles) s P
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = ushr16_4 (s.readVReg128 0#5) ∧
          sf.readVReg128 1#5 = ushr16_4 (s.readVReg128 1#5) ∧
          sf.readVReg128 2#5 = ushr16_4 (s.readVReg128 2#5) ∧
          sf.readVReg128 3#5 = ushr16_4 (s.readVReg128 3#5) ∧
          sf.readVReg128 4#5 = s.readVReg128 0#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 5#5 = s.readVReg128 1#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 6#5 = s.readVReg128 2#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 7#5 = s.readVReg128 3#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 12#5 = s.readVReg128 12#5 ∧
          sf.readVReg128 13#5 = s.readVReg128 13#5 ∧
          sf.readReg64 .x24 = s.readReg64 .x24 ∧ Utf8Frame s sf) P) := by
  change s.pc = base + 0x158#64 at hpc
  show SepWP _ (base + 0x19c#64) _ _ _
  have := stage1_fetch base stage1_decode_0x158
  have := stage1_fetch base stage1_decode_0x15c
  have := stage1_fetch base stage1_decode_0x160
  have := stage1_fetch base stage1_decode_0x164
  have := stage1_fetch base stage1_decode_0x168
  have := stage1_fetch base stage1_decode_0x16c
  have := stage1_fetch base stage1_decode_0x170
  have := stage1_fetch base stage1_decode_0x174
  have := stage1_fetch base stage1_decode_0x178
  have := stage1_fetch base stage1_decode_0x17c
  have := stage1_fetch base stage1_decode_0x180
  have := stage1_fetch base stage1_decode_0x184
  have := stage1_fetch base stage1_decode_0x188
  have := stage1_fetch base stage1_decode_0x18c
  have := stage1_fetch base stage1_decode_0x190
  have := stage1_fetch base stage1_decode_0x194
  have := stage1_fetch base stage1_decode_0x198
  generalize stage1WordsProgram base = prog at *
  simp only [Utf8Frame, GprsEq, VregsEq, utf8KeptGprs, utf8KeptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_and16 (base + 0x158#64) (base + 0x15c#64)
  nstep2 n_and16 (base + 0x15c#64) (base + 0x160#64)
  nstep2 n_and16 (base + 0x160#64) (base + 0x164#64)
  nstep2 n_and16 (base + 0x164#64) (base + 0x168#64)
  nstep1 n_ushr16_4 (base + 0x168#64) (base + 0x16c#64)
  nstep1 n_ushr16_4 (base + 0x16c#64) (base + 0x170#64)
  nstep1 n_ushr16_4 (base + 0x170#64) (base + 0x174#64)
  nstep1 n_ushr16_4 (base + 0x174#64) (base + 0x178#64)
  nstep2 n_orr16 (base + 0x178#64) (base + 0x17c#64)
  nstep2 n_orr16 (base + 0x17c#64) (base + 0x180#64)
  nstep2 n_orr16 (base + 0x180#64) (base + 0x184#64)
  nstepR n_fmovXD (base + 0x184#64) (base + 0x188#64)
  nstepR n_umovD1 (base + 0x188#64) (base + 0x18c#64)
  wp_step
  wp_step
  wp_step
  wp_step
  wp_done

/-- The incomplete-at-end test on the last three high nibbles of a chunk
    (`cmp w10, #12; ccmp w11, #14, #2, lo; ccmp w12, #15, #2, lo`). -/
def incH (h3 : BitVec 128) : Bool :=
  decide (laneN h3 15 ≥ 12#8) || decide (laneN h3 14 ≥ 14#8) || decide (laneN h3 13 ≥ 15#8)

theorem laneN_13 (v : BitVec 128) : laneN v 13 = (v >>> 104).truncate 8 := rfl
theorem laneN_14 (v : BitVec 128) : laneN v 14 = (v >>> 112).truncate 8 := rfl
theorem laneN_15 (v : BitVec 128) : laneN v 15 = (v >>> 120).truncate 8 := rfl
theorem lane32_3 (v : BitVec 128) : lane32 v 3 = (v >>> 96).truncate 32 := rfl
theorem condCC_true : ConditionHolds CondCode.CC { c := true } = false := rfl
theorem condCS_true : ConditionHolds CondCode.CS { c := true } = true := rfl

/-- `x10` after `csetm x10, hs`, as the symbolic executor presents it: all-ones iff the
    `cmp / ccmp / ccmp` chain on the last three high nibbles ends with carry set. -/
def incMask (h3 : BitVec 128) : BitVec 64 :=
  if (if (if (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane32 h3 3) >>> 24)).ult 12#32 = true
          then (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane32 h3 3) >>> 16 &&& 255#64)).ult 14#32
          else ConditionHolds CondCode.CC { c := true }) = true
        then (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane32 h3 3) >>> 8 &&& 255#64)).ult 15#32
        else ConditionHolds CondCode.CC { c := true }) = true
    then 0#64 else 18446744073709551615#64

/-- `x24` after `csel x24, x13, xzr, hs`, as the symbolic executor presents it. -/
def x24Out (h3 : BitVec 128) (a15 : BitVec 8) : BitVec 64 :=
  if (if (if (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane32 h3 3) >>> 24)).ult 12#32 = true
          then (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane32 h3 3) >>> 16 &&& 255#64)).ult 14#32
          else ConditionHolds CondCode.CC { c := true }) = true
        then (15#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane32 h3 3) >>> 8 &&& 255#64))
        else ConditionHolds CondCode.CS { c := true }) = true
    then BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 a15 ||| 8796093024256#64))
    else 0#64

theorem v13_out (h3 : BitVec 128) :
    h3 &&& (incMask h3 ++ incMask h3) = if incH h3 then h3 else 0#128 := by
  simp only [incMask, incH, laneN_13, laneN_14, laneN_15, lane32_3, condCC_true]
  bv_decide

theorem x24_out (h3 : BitVec 128) (a15 : BitVec 8) :
    x24Out h3 a15 = if incH h3 then 0x800#64 ||| a15.zeroExtend 64 else 0#64 := by
  simp only [x24Out, incH, laneN_13, laneN_14, laneN_15, lane32_3, condCC_true, condCS_true]
  bv_decide

theorem slow_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.process_block) (hrun : s.status = .Running)
    (hv8 : s.readVReg128 8#5 = utf8Tbl1HiVec) (hv9 : s.readVReg128 9#5 = utf8Tbl1LoVec)
    (hv10 : s.readVReg128 10#5 = utf8Tbl2HiVec) (hv11 : s.readVReg128 11#5 = splat8 0x0d#8)
    (hv25 : s.readVReg128 25#5 = splat8 0x0f#8)
    (hnz : (lane64 (ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5) |||
          (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 0 |||
        lane64 (ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5) |||
          (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 1 ||| s.readReg64 (Reg.gpr 24#5)) &&& 578721382704613384#64 ≠ 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.stage1a_after_nibbles) s P
      (sepPost (fun sf =>
          (∃ pv, laneN pv 15 = prevA (s.readReg64 .x24) ∧
            sf.readVReg128 12#5 = s.readVReg128 12#5 |||
              slowErr pv (s.readVReg128 0#5) (s.readVReg128 1#5) (s.readVReg128 2#5)
                (s.readVReg128 3#5) (s.readVReg128 13#5)) ∧
          sf.readVReg128 13#5 =
            (if incH (hiV (s.readVReg128 3#5)) then hiV (s.readVReg128 3#5) else 0#128) ∧
          sf.readReg64 .x24 =
            (if incH (hiV (s.readVReg128 3#5))
              then 0x800#64 ||| (lane8 (aV (s.readVReg128 3#5)) 15).zeroExtend 64 else 0#64) ∧
          sf.readVReg128 0#5 = ushr16_4 (s.readVReg128 0#5) ∧
          sf.readVReg128 1#5 = ushr16_4 (s.readVReg128 1#5) ∧
          sf.readVReg128 2#5 = ushr16_4 (s.readVReg128 2#5) ∧
          sf.readVReg128 3#5 = ushr16_4 (s.readVReg128 3#5) ∧
          sf.readVReg128 4#5 = s.readVReg128 0#5 &&& splat8 0x0f#8 ∧
          sf.readVReg128 5#5 = s.readVReg128 1#5 &&& splat8 0x0f#8 ∧
          sf.readVReg128 6#5 = s.readVReg128 2#5 &&& splat8 0x0f#8 ∧
          sf.readVReg128 7#5 = s.readVReg128 3#5 &&& splat8 0x0f#8 ∧
          Utf8Frame s sf) P) := by
  change s.pc = base + 0x158#64 at hpc
  show SepWP _ (base + 0x19c#64) _ _ _
  have := stage1_fetch base stage1_decode_0x158
  have := stage1_fetch base stage1_decode_0x15c
  have := stage1_fetch base stage1_decode_0x160
  have := stage1_fetch base stage1_decode_0x164
  have := stage1_fetch base stage1_decode_0x168
  have := stage1_fetch base stage1_decode_0x16c
  have := stage1_fetch base stage1_decode_0x170
  have := stage1_fetch base stage1_decode_0x174
  have := stage1_fetch base stage1_decode_0x178
  have := stage1_fetch base stage1_decode_0x17c
  have := stage1_fetch base stage1_decode_0x180
  have := stage1_fetch base stage1_decode_0x184
  have := stage1_fetch base stage1_decode_0x188
  have := stage1_fetch base stage1_decode_0x18c
  have := stage1_fetch base stage1_decode_0x190
  have := stage1_fetch base stage1_decode_0x194
  have := stage1_fetch base stage1_decode_0x198
  have := stage1_fetch base stage1_decode_0x5a0
  have := stage1_fetch base stage1_decode_0x5a4
  have := stage1_fetch base stage1_decode_0x5a8
  have := stage1_fetch base stage1_decode_0x5ac
  have := stage1_fetch base stage1_decode_0x5b0
  have := stage1_fetch base stage1_decode_0x5b4
  have := stage1_fetch base stage1_decode_0x5b8
  have := stage1_fetch base stage1_decode_0x5bc
  have := stage1_fetch base stage1_decode_0x5c0
  have := stage1_fetch base stage1_decode_0x5c4
  have := stage1_fetch base stage1_decode_0x5c8
  have := stage1_fetch base stage1_decode_0x5cc
  have := stage1_fetch base stage1_decode_0x5d0
  have := stage1_fetch base stage1_decode_0x5d4
  have := stage1_fetch base stage1_decode_0x5d8
  have := stage1_fetch base stage1_decode_0x5dc
  have := stage1_fetch base stage1_decode_0x5e0
  have := stage1_fetch base stage1_decode_0x5e4
  have := stage1_fetch base stage1_decode_0x5e8
  have := stage1_fetch base stage1_decode_0x5ec
  have := stage1_fetch base stage1_decode_0x5f0
  have := stage1_fetch base stage1_decode_0x5f4
  have := stage1_fetch base stage1_decode_0x5f8
  have := stage1_fetch base stage1_decode_0x5fc
  have := stage1_fetch base stage1_decode_0x600
  have := stage1_fetch base stage1_decode_0x604
  have := stage1_fetch base stage1_decode_0x608
  have := stage1_fetch base stage1_decode_0x60c
  have := stage1_fetch base stage1_decode_0x610
  have := stage1_fetch base stage1_decode_0x614
  have := stage1_fetch base stage1_decode_0x618
  have := stage1_fetch base stage1_decode_0x61c
  have := stage1_fetch base stage1_decode_0x620
  have := stage1_fetch base stage1_decode_0x624
  have := stage1_fetch base stage1_decode_0x628
  have := stage1_fetch base stage1_decode_0x62c
  have := stage1_fetch base stage1_decode_0x630
  have := stage1_fetch base stage1_decode_0x634
  have := stage1_fetch base stage1_decode_0x638
  have := stage1_fetch base stage1_decode_0x63c
  have := stage1_fetch base stage1_decode_0x640
  have := stage1_fetch base stage1_decode_0x644
  have := stage1_fetch base stage1_decode_0x648
  have := stage1_fetch base stage1_decode_0x64c
  have := stage1_fetch base stage1_decode_0x650
  have := stage1_fetch base stage1_decode_0x654
  have := stage1_fetch base stage1_decode_0x658
  have := stage1_fetch base stage1_decode_0x65c
  have := stage1_fetch base stage1_decode_0x660
  have := stage1_fetch base stage1_decode_0x664
  have := stage1_fetch base stage1_decode_0x668
  have := stage1_fetch base stage1_decode_0x66c
  have := stage1_fetch base stage1_decode_0x670
  have := stage1_fetch base stage1_decode_0x674
  have := stage1_fetch base stage1_decode_0x678
  have := stage1_fetch base stage1_decode_0x67c
  have := stage1_fetch base stage1_decode_0x680
  have := stage1_fetch base stage1_decode_0x684
  have := stage1_fetch base stage1_decode_0x688
  have := stage1_fetch base stage1_decode_0x68c
  have := stage1_fetch base stage1_decode_0x690
  have := stage1_fetch base stage1_decode_0x694
  have := stage1_fetch base stage1_decode_0x698
  have := stage1_fetch base stage1_decode_0x69c
  have := stage1_fetch base stage1_decode_0x6a0
  have := stage1_fetch base stage1_decode_0x6a4
  have := stage1_fetch base stage1_decode_0x6a8
  have := stage1_fetch base stage1_decode_0x6ac
  have := stage1_fetch base stage1_decode_0x6b0
  have := stage1_fetch base stage1_decode_0x6b4
  generalize stage1WordsProgram base = prog at *
  simp only [Utf8Frame, GprsEq, VregsEq, utf8KeptGprs, utf8KeptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_and16 (base + 0x158#64) (base + 0x15c#64)
  nstep2 n_and16 (base + 0x15c#64) (base + 0x160#64)
  nstep2 n_and16 (base + 0x160#64) (base + 0x164#64)
  nstep2 n_and16 (base + 0x164#64) (base + 0x168#64)
  nstep1 n_ushr16_4 (base + 0x168#64) (base + 0x16c#64)
  nstep1 n_ushr16_4 (base + 0x16c#64) (base + 0x170#64)
  nstep1 n_ushr16_4 (base + 0x170#64) (base + 0x174#64)
  nstep1 n_ushr16_4 (base + 0x174#64) (base + 0x178#64)
  nstep2 n_orr16 (base + 0x178#64) (base + 0x17c#64)
  nstep2 n_orr16 (base + 0x17c#64) (base + 0x180#64)
  nstep2 n_orr16 (base + 0x180#64) (base + 0x184#64)
  nstepR n_fmovXD (base + 0x184#64) (base + 0x188#64)
  nstepR n_umovD1 (base + 0x188#64) (base + 0x18c#64)
  wp_step
  wp_step
  wp_step
  wp_step
  have hnz' := beq_false_of_ne hnz
  simp only [hnz', Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
  nstep2 n_tbl16 (base + 0x5a0#64) (base + 0x5a4#64)
  nstep2 n_tbl16 (base + 0x5a4#64) (base + 0x5a8#64)
  nstep2 n_tbl16 (base + 0x5a8#64) (base + 0x5ac#64)
  nstep2 n_tbl16 (base + 0x5ac#64) (base + 0x5b0#64)
  nstep2 n_tbl16 (base + 0x5b0#64) (base + 0x5b4#64)
  nstep2 n_tbl16 (base + 0x5b4#64) (base + 0x5b8#64)
  nstep2 n_tbl16 (base + 0x5b8#64) (base + 0x5bc#64)
  nstep2 n_tbl16 (base + 0x5bc#64) (base + 0x5c0#64)
  nstep2 n_and16 (base + 0x5c0#64) (base + 0x5c4#64)
  nstep2 n_and16 (base + 0x5c4#64) (base + 0x5c8#64)
  nstep2 n_and16 (base + 0x5c8#64) (base + 0x5cc#64)
  nstep2 n_and16 (base + 0x5cc#64) (base + 0x5d0#64)
  wp_step
  wp_step
  wp_step
  nstepI n_insB15 (base + 0x5dc#64) (base + 0x5e0#64)
  nstep2 n_ext16 (base + 0x5e0#64) (base + 0x5e4#64)
  nstep2 n_ext16 (base + 0x5e4#64) (base + 0x5e8#64)
  nstep2 n_ext16 (base + 0x5e8#64) (base + 0x5ec#64)
  nstep2 n_ext16 (base + 0x5ec#64) (base + 0x5f0#64)
  nstepR n_umovB15 (base + 0x5f0#64) (base + 0x5f4#64)
  nstep2 n_tbl16 (base + 0x5f4#64) (base + 0x5f8#64)
  nstep2 n_tbl16 (base + 0x5f8#64) (base + 0x5fc#64)
  nstep2 n_tbl16 (base + 0x5fc#64) (base + 0x600#64)
  nstep2 n_tbl16 (base + 0x600#64) (base + 0x604#64)
  nstep2 n_and16 (base + 0x604#64) (base + 0x608#64)
  nstep2 n_and16 (base + 0x608#64) (base + 0x60c#64)
  nstep2 n_and16 (base + 0x60c#64) (base + 0x610#64)
  nstep2 n_and16 (base + 0x610#64) (base + 0x614#64)
  nstep2 n_ext16 (base + 0x614#64) (base + 0x618#64)
  nstep2 n_ext16 (base + 0x618#64) (base + 0x61c#64)
  nstep2 n_ext16 (base + 0x61c#64) (base + 0x620#64)
  nstep2 n_ext16 (base + 0x620#64) (base + 0x624#64)
  nstep2 n_cmhi16 (base + 0x624#64) (base + 0x628#64)
  nstep2 n_cmeq16 (base + 0x628#64) (base + 0x62c#64)
  nstep2 n_cmhi16 (base + 0x62c#64) (base + 0x630#64)
  nstep2 n_cmeq16 (base + 0x630#64) (base + 0x634#64)
  nstep2 n_orr16 (base + 0x634#64) (base + 0x638#64)
  nstep2 n_orr16 (base + 0x638#64) (base + 0x63c#64)
  nstep2 n_add16 (base + 0x63c#64) (base + 0x640#64)
  nstep2 n_add16 (base + 0x640#64) (base + 0x644#64)
  nstep2 n_ext16 (base + 0x644#64) (base + 0x648#64)
  nstep2 n_ext16 (base + 0x648#64) (base + 0x64c#64)
  nstep2 n_ext16 (base + 0x64c#64) (base + 0x650#64)
  nstep2 n_ext16 (base + 0x650#64) (base + 0x654#64)
  nstep2 n_cmhi16 (base + 0x654#64) (base + 0x658#64)
  nstep2 n_cmeq16 (base + 0x658#64) (base + 0x65c#64)
  nstep2 n_cmhi16 (base + 0x65c#64) (base + 0x660#64)
  nstep2 n_cmeq16 (base + 0x660#64) (base + 0x664#64)
  nstep2 n_orr16 (base + 0x664#64) (base + 0x668#64)
  nstep2 n_orr16 (base + 0x668#64) (base + 0x66c#64)
  nstep2 n_add16 (base + 0x66c#64) (base + 0x670#64)
  nstep2 n_add16 (base + 0x670#64) (base + 0x674#64)
  nstep2 n_orr16 (base + 0x674#64) (base + 0x678#64)
  nstep2 n_orr16 (base + 0x678#64) (base + 0x67c#64)
  nstep2 n_orr16 (base + 0x67c#64) (base + 0x680#64)
  nstep2 n_orr16 (base + 0x680#64) (base + 0x684#64)
  nstepR n_umovS3 (base + 0x684#64) (base + 0x688#64)
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  nstepR n_dup2d (base + 0x6ac#64) (base + 0x6b0#64)
  nstep2 n_and16 (base + 0x6b0#64) (base + 0x6b4#64)
  wp_step
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?v12, ?v13, ?x24, ?rest⟩, Entails.refl _⟩
  case rest =>
    and_intros <;>
      first
        | wp_norm_lhs
        | exact Eq.trans (by wp_norm_lhs) (Eq.symm (by assumption))
  case v12 =>
    refine Exists.intro ?pv (And.intro ?hp ?he)
    case he =>
      refine Eq.trans (by wp_norm_lhs) ?_
      rfl
    case hp =>
      show lane8 _ (15 : Fin 16) = _
      rw [lane8_setLane8_15]
      simp only [show ((15 : Fin 16) : Nat) = 15 from rfl, ↓reduceIte]
      generalize s.readReg64 (Reg.gpr 24#5) = x
      simp only [prevA]
      by_cases h : x = 0#64 <;> simp [h]
  case v13 =>
    refine Eq.trans (by wp_norm_lhs) ?_
    exact v13_out (ushr16_4 (s.readVReg128 3#5))
  case x24 =>
    refine Eq.trans (by wp_norm_lhs) ?_
    exact x24_out (ushr16_4 (s.readVReg128 3#5)) (lane8 (aV (s.readVReg128 3#5)) 15)

/-! ## Part 6: The block rule -/

theorem loopConsts_of_utf8Frame {lutBase : BitVec 64} {s sf : State}
    (hc : LoopConsts lutBase s) (hf : Utf8Frame s sf) : LoopConsts lutBase sf := by
  obtain ⟨_, hg, hv⟩ := hf
  exact
    { v8 := (hv _ (by simp [utf8KeptVregs])).trans hc.v8
      v9 := (hv _ (by simp [utf8KeptVregs])).trans hc.v9
      v10 := (hv _ (by simp [utf8KeptVregs])).trans hc.v10
      v11 := (hv _ (by simp [utf8KeptVregs])).trans hc.v11
      v24 := (hv _ (by simp [utf8KeptVregs])).trans hc.v24
      v25 := (hv _ (by simp [utf8KeptVregs])).trans hc.v25
      v26 := (hv _ (by simp [utf8KeptVregs])).trans hc.v26
      v27 := (hv _ (by simp [utf8KeptVregs])).trans hc.v27
      v28 := (hv _ (by simp [utf8KeptVregs])).trans hc.v28
      v29 := (hv _ (by simp [utf8KeptVregs])).trans hc.v29
      v30 := (hv _ (by simp [utf8KeptVregs])).trans hc.v30
      v31 := (hv _ (by simp [utf8KeptVregs])).trans hc.v31
      x25 := (hg _ (by simp [utf8KeptGprs])).trans hc.x25
      x29 := (hg _ (by simp [utf8KeptGprs])).trans hc.x29
      x28 := (hg _ (by simp [utf8KeptGprs])).trans hc.x28
      x27 := (hg _ (by simp [utf8KeptGprs])).trans hc.x27
      x30 := (hg _ (by simp [utf8KeptGprs])).trans hc.x30
      x20 := (hg _ (by simp [utf8KeptGprs])).trans hc.x20 }

/-- **UTF-8 validation of one 64-byte block** (`process_block` → `stage1a_after_nibbles`), covering
    both the ASCII fast path (fall-through) and `.Lutf8_slow` (which branches back to
    `stage1a_after_nibbles`).

    `v0..v3` hold the block `bytes`; on exit they hold its high nibbles and `v4..v7` its low
    nibbles, and the UTF-8 carry `(v12, v13, x24)` has consumed the block. No memory is
    accessed (`P` is an arbitrary frame). `x9..x17`, `v16..v23` and the flags are clobbered. -/
theorem utf8_block_spec (base lutBase : BitVec 64) (s : State) (P : SepProp)
    (bs : List UInt8) (bytes : Fin 64 → UInt8)
    (hpc : s.pc = base + Stage1Labels.process_block) (hrun : s.status = .Running)
    (h0 : ∀ i : Fin 16, lane8 (s.readVReg128 0#5) i = (bytes ⟨i.val, by omega⟩).toBitVec)
    (h1 : ∀ i : Fin 16, lane8 (s.readVReg128 1#5) i = (bytes ⟨16 + i.val, by omega⟩).toBitVec)
    (h2 : ∀ i : Fin 16, lane8 (s.readVReg128 2#5) i = (bytes ⟨32 + i.val, by omega⟩).toBitVec)
    (h3 : ∀ i : Fin 16, lane8 (s.readVReg128 3#5) i = (bytes ⟨48 + i.val, by omega⟩).toBitVec)
    (hc : LoopConsts lutBase s)
    (hinv : Utf8Inv bs (s.readVReg128 12#5) (s.readVReg128 13#5) (s.readReg64 .x24)) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.stage1a_after_nibbles) s P
      (sepPost (fun sf =>
          (∀ i : Fin 16, lane8 (sf.readVReg128 0#5) i =
            (bytes ⟨i.val, by omega⟩).toBitVec >>> 4) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 1#5) i =
            (bytes ⟨16 + i.val, by omega⟩).toBitVec >>> 4) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 2#5) i =
            (bytes ⟨32 + i.val, by omega⟩).toBitVec >>> 4) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 3#5) i =
            (bytes ⟨48 + i.val, by omega⟩).toBitVec >>> 4) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 4#5) i =
            (bytes ⟨i.val, by omega⟩).toBitVec &&& 0x0f#8) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 5#5) i =
            (bytes ⟨16 + i.val, by omega⟩).toBitVec &&& 0x0f#8) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 6#5) i =
            (bytes ⟨32 + i.val, by omega⟩).toBitVec &&& 0x0f#8) ∧
          (∀ i : Fin 16, lane8 (sf.readVReg128 7#5) i =
            (bytes ⟨48 + i.val, by omega⟩).toBitVec &&& 0x0f#8) ∧
          Utf8Inv (bs ++ List.ofFn bytes) (sf.readVReg128 12#5) (sf.readVReg128 13#5)
            (sf.readReg64 .x24) ∧
          LoopConsts lutBase sf ∧ Utf8Frame s sf) P) := by
  have hb0 : ∀ i : Fin 16, lane8 (s.readVReg128 0#5) i = bN bytes (0 + i.val) := fun i => by
    have hlt : i.val < 64 := by omega
    simp only [h0 i, bN, Nat.zero_add, hlt, ↓reduceDIte]
  have hb1 : ∀ i : Fin 16, lane8 (s.readVReg128 1#5) i = bN bytes (16 + i.val) := fun i => by
    have hlt : 16 + i.val < 64 := by omega
    simp only [h1 i, bN, hlt, ↓reduceDIte]
  have hb2 : ∀ i : Fin 16, lane8 (s.readVReg128 2#5) i = bN bytes (32 + i.val) := fun i => by
    have hlt : 32 + i.val < 64 := by omega
    simp only [h2 i, bN, hlt, ↓reduceDIte]
  have hb3 : ∀ i : Fin 16, lane8 (s.readVReg128 3#5) i = bN bytes (48 + i.val) := fun i => by
    have hlt : 48 + i.val < 64 := by omega
    simp only [h3 i, bN, hlt, ↓reduceDIte]
  by_cases hz : (lane64 (ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5) |||
          (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 0 |||
        lane64 (ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5) |||
          (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 1 ||| s.readReg64 (Reg.gpr 24#5)) &&& 578721382704613384#64 = 0#64
  · refine SepWP.mono (fast_exec base s P hpc hrun hz) ?_
    intro sf Pf _ _ ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e12, e13, e24, hfr⟩, hent⟩
    obtain ⟨hascii, hx⟩ := fast_cond bytes _ _ _ _ _ hb0 hb1 hb2 hb3 hz
    refine ⟨⟨fun i => by rw [e0, lane8_ushr16_4, h0 i], fun i => by rw [e1, lane8_ushr16_4, h1 i],
      fun i => by rw [e2, lane8_ushr16_4, h2 i], fun i => by rw [e3, lane8_ushr16_4, h3 i],
      fun i => by rw [e4, lane8_and, hc.v25, lane8_splat8, h0 i],
      fun i => by rw [e5, lane8_and, hc.v25, lane8_splat8, h1 i],
      fun i => by rw [e6, lane8_and, hc.v25, lane8_splat8, h2 i],
      fun i => by rw [e7, lane8_and, hc.v25, lane8_splat8, h3 i],
      ?_, loopConsts_of_utf8Frame hc hfr, hfr⟩, hent⟩
    rw [e12, e13, e24]
    exact utf8Inv_fast bytes hinv hascii hx
  · refine SepWP.mono (slow_exec base s P hpc hrun hc.v8 hc.v9 hc.v10 hc.v11 hc.v25 hz) ?_
    intro sf Pf _ _ ⟨⟨⟨pv, hpv, e12⟩, e13, e24, e0, e1, e2, e3, e4, e5, e6, e7, hfr⟩, hent⟩
    refine ⟨⟨fun i => by rw [e0, lane8_ushr16_4, h0 i], fun i => by rw [e1, lane8_ushr16_4, h1 i],
      fun i => by rw [e2, lane8_ushr16_4, h2 i], fun i => by rw [e3, lane8_ushr16_4, h3 i],
      fun i => by rw [e4, lane8_and, lane8_splat8, h0 i],
      fun i => by rw [e5, lane8_and, lane8_splat8, h1 i],
      fun i => by rw [e6, lane8_and, lane8_splat8, h2 i],
      fun i => by rw [e7, lane8_and, lane8_splat8, h3 i],
      ?_, loopConsts_of_utf8Frame hc hfr, hfr⟩, hent⟩
    have hE := slowErr_zero_iff bytes pv _ _ _ _ (s.readVReg128 13#5) (s.readReg64 .x24)
      hb0 hb1 hb2 hb3 hpv
    have H3 := laneN_hiV bytes (s.readVReg128 13#5) (s.readVReg128 3#5) 48 hb3
    have l13 : laneN (hiV (s.readVReg128 3#5)) 13 = bN bytes 61 >>> 4 := by
      simpa [hiS] using H3 13 (by omega)
    have l14 : laneN (hiV (s.readVReg128 3#5)) 14 = bN bytes 62 >>> 4 := by
      simpa [hiS] using H3 14 (by omega)
    have l15 : laneN (hiV (s.readVReg128 3#5)) 15 = bN bytes 63 >>> 4 := by
      simpa [hiS] using H3 15 (by omega)
    have hinc : incH (hiV (s.readVReg128 3#5)) =
        utf8Incomplete (bN bytes 61) (bN bytes 62) (bN bytes 63) := by
      simp only [incH, utf8Incomplete, l13, l14, l15]
    have hA' : laneN (aV (s.readVReg128 3#5)) 15 = utf8Byte1A (bN bytes 63) := by
      have := laneN_aV bytes (s.readReg64 .x24) (s.readVReg128 3#5) 48 hb3 15 (by omega)
      simpa [aS] using this
    have hA : lane8 (aV (s.readVReg128 3#5)) 15 = utf8Byte1A (bN bytes 63) := hA'
    rw [e12, e13, e24, hinc, hA]
    exact utf8Inv_slow bytes _ _ hinv hE l13 l14 l15

end SimdJson.Proofs.Utf8Asm
