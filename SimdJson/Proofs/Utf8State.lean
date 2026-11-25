import SimdJson.Proofs.Stage1Math
import SimdJson.Proofs.NeonSteps
import SimdJson.Proofs.Stage1Consts

/-!
# Pure UTF-8 Carry & Deferred-Carry Invariants (3-Mode Kernel)

Machine-independent UTF-8 invariants shared across Mode 0, Mode 1, Mode 2, and Drain:
* `Utf8Inv bs v12 v13 x24`: standard carry invariant (used in Mode 0, Mode 1, and Drain).
  - Updated for the 3-mode kernel: `x24` uses bit 15 (`0x8000#64`) as the incomplete marker,
    and when not incomplete (`x24 = 0#64`), `v13` need only satisfy `laneN 13 < 15 ∧ laneN 14 < 14 ∧ laneN 15 < 12`
    (no zeroing of `v13` required!).
* `Utf8DeferredInv bs v12 v13 v30`: deferred-incomplete carry invariant (used in Mode 2),
  where `v30.b[15]` holds `utf8Byte1A st.p1` and `v13` holds `hi(p3..p1)` directly, deferring
  the incomplete check until Mode 2 exits (`.Lutf8_switch_to_bs` or `.Ldrain_ring_sync`).
-/

namespace SimdJson.Proofs.Utf8State

open SimdJson.Spec SimdJson.Proofs.Stage1Math SimdJson.Proofs.NeonSteps
open SimdJson.Proofs.Stage1Consts

/-! ## Part 1: KL ↔ DFA simulation -/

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

/-! ## Part 2: Nat-indexed views of a 64-byte block -/

/-- Byte lane `k` of a 128-bit vector, without the `Fin 16` bound. -/
def laneN (v : BitVec 128) (k : Nat) : BitVec 8 := (v >>> (k * 8)).truncate 8

theorem lane8_eq_laneN (v : BitVec 128) (i : Fin 16) : lane8 v i = laneN v i.val := rfl

/-- Byte `j` of the block (`0` outside it). -/
def bN (bytes : Fin 64 → UInt8) (j : Nat) : BitVec 8 :=
  if h : j < 64 then (bytes ⟨j, h⟩).toBitVec else 0#8

/-- The `A` summary of the byte before the block, recovered from `x24` by
    `cmp x24, #0; mov w9, #2; csel w9, w24, w9, ne`. -/
def prevA (x24 : BitVec 64) : BitVec 8 := if x24 = 0#64 then 0x02#8 else x24.truncate 8

/-- High-nibble stream: positions `0..15` are `v13`, `16 + j` is `hi(bytes[j])`. -/
def hiS (v13 : BitVec 128) (bytes : Fin 64 → UInt8) (k : Nat) : BitVec 8 :=
  if k < 16 then laneN v13 k else bN bytes (k - 16) >>> 4

/-- `A` stream parameterized by the carried byte `aPrev`: position `15` is `aPrev`,
    `16 + j` is `utf8Byte1A (bytes[j])`. -/
def aSA (aPrev : BitVec 8) (bytes : Fin 64 → UInt8) (k : Nat) : BitVec 8 :=
  if k < 16 then aPrev else utf8Byte1A (bN bytes (k - 16))

/-- Error byte computed by the commuted Keiser-Lemire slow path for byte `j`,
    given previous high-nibble vector `v13` and previous `A` byte `aPrev`. -/
def blockErrA (v13 : BitVec 128) (aPrev : BitVec 8) (bytes : Fin 64 → UInt8) (j : Nat) : BitVec 8 :=
  (aSA aPrev bytes (j + 15) &&& utf8Tbl2Hi (hiS v13 bytes (j + 16))) +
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

/-- Direct lookbehind presentation: `(v13, aPrev)` directly encodes `st.p3, st.p2, st.p1`. -/
def CarryEncA (st : KlState) (v13 : BitVec 128) (aPrev : BitVec 8) : Prop :=
  laneN v13 13 = st.p3 >>> 4 ∧ laneN v13 14 = st.p2 >>> 4 ∧ laneN v13 15 = st.p1 >>> 4 ∧
    aPrev = utf8Byte1A st.p1

theorem blockErrA_eq (st : KlState) (v13 : BitVec 128) (aPrev : BitVec 8)
    (bytes : Fin 64 → UInt8) (hc : CarryEncA st v13 aPrev) (j : Nat) :
    blockErrA v13 aPrev bytes j =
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
  have ha : ∀ k, 15 ≤ k → aSA aPrev bytes k = utf8Byte1A (bS st bytes k) := by
    intro k hk
    unfold aSA bS
    by_cases e15 : k = 15
    · subst e15; simpa using hA
    have : ¬ k < 16 := by omega
    have e13 : k ≠ 13 := by omega
    have e14 : k ≠ 14 := by omega
    simp [e13, e14, e15, this]
  simp only [blockErrA, utf8StepErr, utf8Sc]
  rw [ha _ (by omega), hh _ (by omega), hh _ (by omega), hh _ (by omega)]

/-- Key non-zeroed `v13` equivalence: when `laneN v13 13 < 15`, `laneN v13 14 < 14`, and
    `laneN v13 15 < 12` (which holds whenever the previous block ended without an incomplete
    UTF-8 sequence), `blockErrA v13 0x02#8 bytes j` is IDENTICAL to `blockErrA 0#128 0x02#8 bytes j`! -/
theorem blockErrA_eq_zero_of_complete (v13 : BitVec 128) (bytes : Fin 64 → UInt8)
    (h13 : laneN v13 13 < 15#8) (h14 : laneN v13 14 < 14#8) (h15 : laneN v13 15 < 12#8)
    (j : Nat) :
    blockErrA v13 0x02#8 bytes j = blockErrA 0#128 0x02#8 bytes j := by
  unfold blockErrA
  have h0_13 : laneN 0#128 13 = 0#8 := by decide
  have h0_14 : laneN 0#128 14 = 0#8 := by decide
  have h0_15 : laneN 0#128 15 = 0#8 := by decide
  have hhi16 : hiS v13 bytes (j + 16) = hiS 0#128 bytes (j + 16) := by
    unfold hiS; simp [show ¬(j + 16 < 16) by omega]
  rw [hhi16]
  rcases j with _ | _ | _ | j
  · -- j = 0: reads hiS 14 (lane 14 < 14) and hiS 13 (lane 13 < 15)
    simp only [hiS, show (0 + 14 < 16) from by decide, show (0 + 13 < 16) from by decide,
      ↓reduceIte, h0_13, h0_14]
    have c1 : ¬ (laneN v13 14 > 13#8) := by bv_omega
    have c2 : (laneN v13 13 == 15#8) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    simp [c1, c2]
  · -- j = 1: reads hiS 15 (lane 15 < 12) and hiS 14 (lane 14 < 14)
    simp only [hiS, show (1 + 14 < 16) from by decide, show (1 + 13 < 16) from by decide,
      ↓reduceIte, h0_14, h0_15]
    have c1 : ¬ (laneN v13 15 > 13#8) := by bv_omega
    have c2 : (laneN v13 14 == 15#8) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    simp [c1, c2]
  · -- j = 2: reads hiS 16 (identical) and hiS 15 (lane 15 < 12)
    simp only [hiS, show ¬ (2 + 14 < 16) from by decide, show (2 + 13 < 16) from by decide,
      ↓reduceIte, h0_15]
    have c2 : (laneN v13 15 == 15#8) = false := by
      rw [beq_eq_false_iff_ne]; bv_omega
    simp [c2]
  · -- j ≥ 3: reads only bytes, never v13
    simp only [hiS, show ¬ (j + 3 + 14 < 16) by omega, show ¬ (j + 3 + 13 < 16) by omega,
      ↓reduceIte]

/-! ## Part 3: Standard carry invariant `Utf8Inv` (Mode 0, Mode 1, Drain) -/

/-- How an `ok` Keiser–Lemire state `st` is stored in `(v13, x24)`:
    either complete (`x24 = 0`, `v13` lanes 13..15 below incomplete thresholds),
    or incomplete (`x24 = 0x8000 | A(p1)`, `v13` lanes 13..15 = `hi(p3..p1)`). -/
def CarryOf (st : KlState) (v13 : BitVec 128) (x24 : BitVec 64) : Prop :=
  (utf8Incomplete st.p3 st.p2 st.p1 = false ∧ x24 = 0#64 ∧
    laneN v13 13 < 15#8 ∧ laneN v13 14 < 14#8 ∧ laneN v13 15 < 12#8) ∨
  (utf8Incomplete st.p3 st.p2 st.p1 = true ∧
    x24 = 0x8000#64 ||| (utf8Byte1A st.p1).zeroExtend 64 ∧
    laneN v13 13 = st.p3 >>> 4 ∧ laneN v13 14 = st.p2 >>> 4 ∧ laneN v13 15 = st.p1 >>> 4)

/-- Standard UTF-8 carry invariant (`v12` = accumulated error, `v13` = previous high nibbles,
    `x24` = previous-incomplete marker `0x8000 | A` or `0`). -/
def Utf8Inv (bs : List UInt8) (v12 v13 : BitVec 128) (x24 : BitVec 64) : Prop :=
  ∃ st : KlState, klMatchesDfa st (bs.foldl dfaStep .start) ∧
    (st.ok = false → v12 ≠ 0#128) ∧
    (st.ok = true → v12 = 0#128 ∧ CarryOf st v13 x24)

theorem utf8Inv_init : Utf8Inv [] 0#128 0#128 0#64 := by
  refine ⟨{}, ?_, fun h => absurd h (by decide), fun _ => ⟨rfl, Or.inl ⟨by decide, rfl, by decide, by decide, by decide⟩⟩⟩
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

/-- **Fast path (Mode 0 & Mode 1).** If the block is all ASCII and `x24` has none of the
    `0x8888...` bits (in particular `x24 = 0`), skipping UTF-8 preserves `Utf8Inv`. -/
theorem utf8Inv_fast {bs : List UInt8} {v12 v13 : BitVec 128} {x24 : BitVec 64}
    (bytes : Fin 64 → UInt8) (h : Utf8Inv bs v12 v13 x24)
    (hascii : ∀ j, bytes j ≤ 0x7f) (hx : x24 &&& 0x8888888888888888#64 = 0#64) :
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
    rcases hc with ⟨hinc, hx0, h13, h14, h15⟩ | ⟨_, hxb, _⟩
    · have hq := matches_ok_complete hm hok hinc
      refine ⟨{}, ?_, fun h => absurd h (by decide),
        fun _ => ⟨h12, Or.inl ⟨by decide, hx0, h13, h14, h15⟩⟩⟩
      rw [List.foldl_append, hq, dfa_ascii_block_preserves_start _ (by
        intro b hb
        obtain ⟨j, rfl⟩ := (List.mem_ofFn).mp hb
        exact hascii j)]
      exact ⟨rfl, by decide, by decide, by decide, by decide⟩
    · exfalso
      rw [hxb] at hx
      bv_decide

private theorem utf8Incomplete_false_bounds {p3 p2 p1 : BitVec 8}
    (h : utf8Incomplete p3 p2 p1 = false) :
    p3 >>> 4 < 15#8 ∧ p2 >>> 4 < 14#8 ∧ p1 >>> 4 < 12#8 := by
  unfold utf8Incomplete at h
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-- **Slow path (Mode 1 `.Lbs_utf8_slow`).** Note `v13` is ALWAYS set to `hi3` without zeroing! -/
theorem utf8Inv_slow {bs : List UInt8} {v12 v13 : BitVec 128} {x24 : BitVec 64}
    (bytes : Fin 64 → UInt8) (E hi3 : BitVec 128) (h : Utf8Inv bs v12 v13 x24)
    (hE : E = 0#128 ↔ ∀ j, j < 64 → blockErrA v13 (prevA x24) bytes j = 0#8)
    (h13 : laneN hi3 13 = bN bytes 61 >>> 4) (h14 : laneN hi3 14 = bN bytes 62 >>> 4)
    (h15 : laneN hi3 15 = bN bytes 63 >>> 4) :
    Utf8Inv (bs ++ List.ofFn bytes) (v12 ||| E) hi3
      (if utf8Incomplete (bN bytes 61) (bN bytes 62) (bN bytes 63)
        then 0x8000#64 ||| (utf8Byte1A (bN bytes 63)).zeroExtend 64 else 0#64) := by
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
    obtain ⟨stm, hmm, hokm, hblock⟩ : ∃ stm : KlState,
        klMatchesDfa stm (bs.foldl dfaStep .start) ∧ stm.ok = true ∧
        (∀ j, blockErrA v13 (prevA x24) bytes j =
          utf8StepErr (bS stm bytes (j + 13)) (bS stm bytes (j + 14))
            (bS stm bytes (j + 15)) (bS stm bytes (j + 16))) := by
      rcases hc with ⟨hinc, hx0, c13, c14, c15⟩ | ⟨_, hxb, c13, c14, c15⟩
      · have hq := matches_ok_complete hm hok hinc
        refine ⟨{}, ?_, rfl, fun j => ?_⟩
        · rw [hq]; exact ⟨rfl, by decide, by decide, by decide, by decide⟩
        · subst hx0
          have hp0 : prevA 0#64 = 0x02#8 := rfl
          rw [hp0, blockErrA_eq_zero_of_complete v13 bytes c13 c14 c15 j]
          exact blockErrA_eq {} 0#128 0x02#8 bytes ⟨by decide, by decide, by decide, by decide⟩ j
      · refine ⟨st, hm, hok, fun j => blockErrA_eq st v13 (prevA x24) bytes ⟨c13, c14, c15, ?_⟩ j⟩
        rw [hxb]
        unfold prevA
        generalize utf8Byte1A st.p1 = a
        have hne : (0x8000#64 ||| BitVec.zeroExtend 64 a) ≠ 0#64 := by bv_decide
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
        rw [hblock j]
        exact eq_of_beq (hA j (List.mem_range.mpr hj))
      · intro hB j hj
        rw [← hblock j, hB j (List.mem_range.mp hj)]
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
      | false =>
        obtain ⟨b13, b14, b15⟩ := utf8Incomplete_false_bounds hinc
        exact Or.inl ⟨hinc, by simp, by rw [h13]; exact b13, by rw [h14]; exact b14, by rw [h15]; exact b15⟩
      | true =>
        exact Or.inr ⟨hinc, by simp, by simpa using h13, by simpa using h14, by simpa using h15⟩

/-! ## Part 4: Deferred carry invariant `Utf8DeferredInv` (Mode 2) -/

/-- Mode 2 UTF-8 invariant: either complete (with `v30.b[15] = 0x02` and `v13` lanes 13..15 below
    incomplete thresholds, e.g. upon entering Mode 2 from Mode 0), or `v30.b[15]` directly holds
    `utf8Byte1A st.p1` and `v13` directly holds `hi(p3..p1)`. The incomplete check (`x24`) is
    deferred until exiting Mode 2. -/
def Utf8DeferredInv (bs : List UInt8) (v12 v13 v30 : BitVec 128) : Prop :=
  ∃ st : KlState, klMatchesDfa st (bs.foldl dfaStep .start) ∧
    (st.ok = false → v12 ≠ 0#128) ∧
    (st.ok = true → v12 = 0#128 ∧
      ((utf8Incomplete st.p3 st.p2 st.p1 = false ∧ laneN v30 15 = 0x02#8 ∧
          laneN v13 13 < 15#8 ∧ laneN v13 14 < 14#8 ∧ laneN v13 15 < 12#8) ∨
       (laneN v13 13 = st.p3 >>> 4 ∧ laneN v13 14 = st.p2 >>> 4 ∧
          laneN v13 15 = st.p1 >>> 4 ∧ laneN v30 15 = utf8Byte1A st.p1)))

/-- Entering Mode 2 from Mode 0 (`.Lenter_utf8_nobs`): given `Utf8Inv bs v12 v13 0#64` (even with
    nonzero `v12`/`v13` from an earlier Mode 1/2 stay!), `ins v30.b[15], #0x02` establishes
    `Utf8DeferredInv bs v12 v13 v30`. -/
theorem utf8Deferred_of_nobs {bs : List UInt8} {v12 v13 v30 : BitVec 128}
    (h : Utf8Inv bs v12 v13 0#64) (hv30 : laneN v30 15 = 0x02#8) :
    Utf8DeferredInv bs v12 v13 v30 := by
  obtain ⟨st, hm, hbad, hgood⟩ := h
  refine ⟨st, hm, hbad, fun hok => ?_⟩
  obtain ⟨h12, hc⟩ := hgood hok
  rcases hc with ⟨hinc, _, b13, b14, b15⟩ | ⟨_, hxb, _⟩
  · exact ⟨h12, Or.inl ⟨hinc, hv30, b13, b14, b15⟩⟩
  · exfalso; bv_decide

/-- Stepping Mode 2 by one 64-byte block (`.Lutf8_nobs_do_utf8`):
    no `incomplete` computation needed; simply sets `v12 := v12 ||| E`, `v13 := hi3`, `v30 := a3`. -/
theorem utf8Deferred_step {bs : List UInt8} {v12 v13 v30 : BitVec 128}
    (bytes : Fin 64 → UInt8) (E hi3 a3 : BitVec 128) (h : Utf8DeferredInv bs v12 v13 v30)
    (hE : E = 0#128 ↔ ∀ j, j < 64 → blockErrA v13 (laneN v30 15) bytes j = 0#8)
    (h13 : laneN hi3 13 = bN bytes 61 >>> 4) (h14 : laneN hi3 14 = bN bytes 62 >>> 4)
    (h15 : laneN hi3 15 = bN bytes 63 >>> 4) (ha15 : laneN a3 15 = utf8Byte1A (bN bytes 63)) :
    Utf8DeferredInv (bs ++ List.ofFn bytes) (v12 ||| E) hi3 a3 := by
  obtain ⟨st, hm, hbad, hgood⟩ := h
  cases hok : st.ok with
  | false =>
    have hq := matches_ok_false hm hok
    refine ⟨st, ?_, fun _ => ?_, fun h => absurd h (by simp [hok])⟩
    · rw [List.foldl_append, hq, dfa_foldl_err]; exact hok
    · have := hbad hok; bv_decide
  | true =>
    obtain ⟨h12, hc⟩ := hgood hok
    obtain ⟨stm, hmm, hokm, hblock⟩ : ∃ stm : KlState,
        klMatchesDfa stm (bs.foldl dfaStep .start) ∧ stm.ok = true ∧
        (∀ j, blockErrA v13 (laneN v30 15) bytes j =
          utf8StepErr (bS stm bytes (j + 13)) (bS stm bytes (j + 14))
            (bS stm bytes (j + 15)) (bS stm bytes (j + 16))) := by
      rcases hc with ⟨hinc, hv30, b13, b14, b15⟩ | ⟨c13, c14, c15, cA⟩
      · have hq := matches_ok_complete hm hok hinc
        refine ⟨{}, ?_, rfl, fun j => ?_⟩
        · rw [hq]; exact ⟨rfl, by decide, by decide, by decide, by decide⟩
        · rw [hv30, blockErrA_eq_zero_of_complete v13 bytes b13 b14 b15 j]
          exact blockErrA_eq {} 0#128 0x02#8 bytes ⟨by decide, by decide, by decide, by decide⟩ j
      · exact ⟨st, hm, hok, fun j => blockErrA_eq st v13 (laneN v30 15) bytes ⟨c13, c14, c15, cA⟩ j⟩
    have hfold := klFold_block stm bytes
    have hm' := klFold_matches (List.ofFn bytes) stm _ hmm
    rw [← List.foldl_append] at hm'
    have hall : (List.range 64).all (fun j =>
          utf8StepErr (bS stm bytes (j + 13)) (bS stm bytes (j + 14)) (bS stm bytes (j + 15))
            (bS stm bytes (j + 16)) == 0#8) = true ↔ E = 0#128 := by
      rw [hE, List.all_eq_true]
      constructor
      · intro hA j hj
        rw [hblock j]
        exact eq_of_beq (hA j (List.mem_range.mpr hj))
      · intro hB j hj
        rw [← hblock j, hB j (List.mem_range.mp hj)]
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
      exact ⟨by rw [h12, hE']; rfl, Or.inr ⟨h13, h14, h15, ha15⟩⟩

/-- Materializing `x24` from `(v13, v30)` when exiting Mode 2 (`.Lutf8_switch_to_bs` or
    `.Ldrain_ring_sync`): converts `Utf8DeferredInv` directly into `Utf8Inv`! -/
def materializeIncomplete (v13 v30 : BitVec 128) : BitVec 64 :=
  if laneN v13 15 ≥ 12#8 ∨ laneN v13 14 ≥ 14#8 ∨ laneN v13 13 ≥ 15#8 then
    0x8000#64 ||| (laneN v30 15).zeroExtend 64
  else
    0#64

theorem utf8Inv_of_deferred {bs : List UInt8} {v12 v13 v30 : BitVec 128}
    (h : Utf8DeferredInv bs v12 v13 v30) :
    Utf8Inv bs v12 v13 (materializeIncomplete v13 v30) := by
  obtain ⟨st, hm, hbad, hgood⟩ := h
  refine ⟨st, hm, hbad, fun hok => ?_⟩
  obtain ⟨h12, hc⟩ := hgood hok
  refine ⟨h12, ?_⟩
  unfold materializeIncomplete
  rcases hc with ⟨hinc, _, b13, b14, b15⟩ | ⟨c13, c14, c15, cA⟩
  · have hnot : ¬ (laneN v13 15 ≥ 12#8 ∨ laneN v13 14 ≥ 14#8 ∨ laneN v13 13 ≥ 15#8) := by
      bv_omega
    simp only [hnot, ↓reduceIte]
    exact Or.inl ⟨hinc, rfl, b13, b14, b15⟩
  · have hiff : (laneN v13 15 ≥ 12#8 ∨ laneN v13 14 ≥ 14#8 ∨ laneN v13 13 ≥ 15#8) ↔
        utf8Incomplete st.p3 st.p2 st.p1 = true := by
      rw [c13, c14, c15]
      unfold utf8Incomplete
      bv_decide
    cases hinc : utf8Incomplete st.p3 st.p2 st.p1 with
    | false =>
      have hnot : ¬ (laneN v13 15 ≥ 12#8 ∨ laneN v13 14 ≥ 14#8 ∨ laneN v13 13 ≥ 15#8) := by
        rw [hiff, hinc]; decide
      simp only [hnot, ↓reduceIte]
      obtain ⟨b13, b14, b15⟩ := utf8Incomplete_false_bounds hinc
      exact Or.inl ⟨hinc, rfl, by rw [c13]; exact b13, by rw [c14]; exact b14, by rw [c15]; exact b15⟩
    | true =>
      have hyes : laneN v13 15 ≥ 12#8 ∨ laneN v13 14 ≥ 14#8 ∨ laneN v13 13 ≥ 15#8 := by
        rw [hiff, hinc]
      simp only [hyes, ↓reduceIte, cA]
      exact Or.inr ⟨hinc, rfl, c13, c14, c15⟩

/-- Returning from Mode 2 to Mode 0 (`.Lutf8_to_mode0`) after a pure-ASCII block:
    `v13` lanes 13..15 are `< 8`, so `materializeIncomplete v13 v30 = 0#64` and `x24 := 0`
    establishes `Utf8Inv bs v12 v13 0#64`. -/
theorem utf8Inv_zero_of_deferred {bs : List UInt8} {v12 v13 v30 : BitVec 128}
    (h : Utf8DeferredInv bs v12 v13 v30)
    (b13 : laneN v13 13 < 15#8) (b14 : laneN v13 14 < 14#8) (b15 : laneN v13 15 < 12#8) :
    Utf8Inv bs v12 v13 0#64 := by
  have hm := utf8Inv_of_deferred h
  have hz : materializeIncomplete v13 v30 = 0#64 := by
    unfold materializeIncomplete
    have hnot : ¬ (laneN v13 15 ≥ 12#8 ∨ laneN v13 14 ≥ 14#8 ∨ laneN v13 13 ≥ 15#8) := by
      bv_omega
    simp [hnot]
  rwa [hz] at hm

end SimdJson.Proofs.Utf8State
