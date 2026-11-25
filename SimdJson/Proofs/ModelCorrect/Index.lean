import SimdJson.Proofs.Stage1Compose
import SimdJson.Model.Stage2
import SimdJson.Proofs.JsonSpecFuel

/-!
# Stage 1's indices as a list recursion

`ix st l off` is the list of positions Stage 1 emits while scanning the bytes `l` (the first at
absolute position `off`) from scanner state `st`. `stage1IndexGlobal` is `ix {} input 0`
(`indices_eq_ix`), and the lemmas below describe, token by token, what the index list looks
like at a token boundary of a JSON text (state `C0`: outside a string, not escaped, not inside
a scalar).
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Proofs.Stage1Compose

/-- Positions emitted by the Stage 1 scanner on `l` from state `st`, `l` starting at `off`. -/
def ix : Stage1State → List UInt8 → Nat → List Nat
  | _, [], _ => []
  | st, b :: t, off =>
    if (stage1StepGlobal st b).1 then off :: ix (stage1StepGlobal st b).2 t (off + 1)
    else ix (stage1StepGlobal st b).2 t (off + 1)

/-- Token boundary: outside a string, not escaped, not inside a scalar. -/
def C0 : Stage1State := ⟨false, false, false⟩
/-- Inside a string, not escaped. -/
def S1 : Stage1State := ⟨true, false, false⟩
/-- Just after a scalar byte. -/
def P1 : Stage1State := ⟨false, false, true⟩

theorem ix_cons (st : Stage1State) (b : UInt8) (t : List UInt8) (off : Nat) :
    ix st (b :: t) off =
      (if (stage1StepGlobal st b).1 then [off] else []) ++ ix (stage1StepGlobal st b).2 t (off + 1) := by
  simp only [ix]; split <;> simp

/-! ## The reference indexer is `ix` -/

theorem filter_range'_eq_ix (g : Nat → UInt8) (st0 : Stage1State) :
    ∀ (m a : Nat), (List.range' a m).filter (emitAt g st0) =
      ix (stateAt g st0 a) ((List.range' a m).map g) a := by
  intro m
  induction m with
  | zero => intro a; simp [ix]
  | succ m ih =>
    intro a
    rw [List.range'_succ, List.filter_cons, List.map_cons, ix, ih (a + 1)]
    rfl

theorem map_get_range (input : ByteArray) :
    (List.range input.size).map input.get! = input.data.toList := by
  obtain ⟨data⟩ := input
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, Array.length_toList]; rfl
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList, ByteArray.get!]
    simp only [List.length_map, List.length_range] at h1
    exact getElem!_pos data i h1

theorem indices_eq_ix (input : ByteArray) :
    (stage1IndexGlobal input).indices.toList = ix C0 input.data.toList 0 := by
  rw [stage1IndexGlobal_eq_scan]
  simp only [List.toList_toArray]
  rw [List.range_eq_range', filter_range'_eq_ix, ← List.range_eq_range', map_get_range]
  rfl

/-! ## Byte classes -/

/-- A byte that continues a scalar run: not whitespace, not structural, not a quote, not a
    backslash. -/
def scalarByte (b : UInt8) : Bool :=
  !isWhitespace b && !isStructuralOp b && b != 0x22 && b != 0x5c

theorem isWhitespace_iff (b : UInt8) :
    isWhitespace b = true ↔ (b = 0x20 ∨ b = 0x09 ∨ b = 0x0a ∨ b = 0x0d) := by
  simp [isWhitespace, or_assoc]

theorem isStructuralOp_iff (b : UInt8) :
    isStructuralOp b = true ↔
      (b = 0x7b ∨ b = 0x7d ∨ b = 0x5b ∨ b = 0x5d ∨ b = 0x3a ∨ b = 0x2c) := by
  simp [isStructuralOp, or_assoc]

theorem isTerminator_iff (b : UInt8) :
    SimdJson.Model.Stage2.isTerminator b = true ↔
      (b = 0x20 ∨ b = 0x09 ∨ b = 0x0a ∨ b = 0x0d ∨ b = 0x2c ∨ b = 0x5d ∨ b = 0x7d) := by
  simp only [SimdJson.Model.Stage2.isTerminator, SimdJson.Format.Stage2Tables.terminator]
  constructor
  · intro h
    split at h
    · rename_i h'
      rcases h' with h' | h' | h' | h' | h' | h' | h' <;>
        simp [← UInt8.toNat_inj, h']
    · simp at h
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## One byte at a token boundary -/

theorem ix_ws {b : UInt8} (hb : isWhitespace b = true) (x : Bool) (t : List UInt8) (off : Nat) :
    ix ⟨false, false, x⟩ (b :: t) off = ix C0 t (off + 1) := by
  rw [isWhitespace_iff] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> simp [ix, stage1StepGlobal, isStructuralOp,
    isWhitespace, C0]

theorem ix_struct {b : UInt8} (hb : isStructuralOp b = true) (x : Bool) (t : List UInt8)
    (off : Nat) : ix ⟨false, false, x⟩ (b :: t) off = off :: ix C0 t (off + 1) := by
  rw [isStructuralOp_iff] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ix, stage1StepGlobal,
    isStructuralOp, C0]

theorem ix_quote (x : Bool) (t : List UInt8) (off : Nat) :
    ix ⟨false, false, x⟩ (0x22 :: t) off = off :: ix S1 t (off + 1) := by
  simp [ix, stage1StepGlobal, S1]

theorem ix_scalar_start {b : UInt8} (hb : scalarByte b = true) (t : List UInt8) (off : Nat) :
    ix C0 (b :: t) off = off :: ix P1 t (off + 1) := by
  simp only [scalarByte, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  have h5 : (b == 0x5c) = false := by simp [h4]
  simp [ix, stage1StepGlobal, C0, P1, h1, h2, h3, h5]

theorem ix_scalar_cont {b : UInt8} (hb : scalarByte b = true) (t : List UInt8) (off : Nat) :
    ix P1 (b :: t) off = ix P1 t (off + 1) := by
  simp only [scalarByte, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hb
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb
  have h5 : (b == 0x5c) = false := by simp [h4]
  simp [ix, stage1StepGlobal, P1, h1, h2, h3, h5]

theorem ix_scalar_run (w t : List UInt8) (hw : ∀ x ∈ w, scalarByte x = true) (off : Nat) :
    ix P1 (w ++ t) off = ix P1 t (off + w.length) := by
  induction w generalizing off with
  | nil => simp
  | cons b w ih =>
    rw [List.cons_append, ix_scalar_cont (hw b (by simp)), ih (fun x hx => hw x (by simp [hx]))]
    simp only [List.length_cons]; congr 1; omega

theorem ix_P1_term {b : UInt8} (hb : SimdJson.Model.Stage2.isTerminator b = true)
    (t : List UInt8) (off : Nat) : ix P1 (b :: t) off = ix C0 (b :: t) off := by
  rw [isTerminator_iff] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ix, stage1StepGlobal, isStructuralOp, isWhitespace, C0, P1]

/-- At a token boundary the first non-whitespace byte is emitted. -/
theorem ix_C0_nonws {b : UInt8} (hb : isWhitespace b = false) (t : List UInt8) (off : Nat) :
    ix C0 (b :: t) off = off :: ix (stage1StepGlobal C0 b).2 t (off + 1) := by
  have : (stage1StepGlobal C0 b).1 = true := by
    simp only [stage1StepGlobal, C0]
    by_cases h34 : b = 0x22 <;> by_cases hs : isStructuralOp b = true <;> simp_all
  simp [ix, this]

theorem ix_skipWs (l : List UInt8) (off : Nat) :
    ix C0 l off = ix C0 (skipWs l) (off + (l.length - (skipWs l).length)) := by
  induction l generalizing off with
  | nil => simp [skipWs]
  | cons b t ih =>
    by_cases hb : isWhitespace b = true
    · have h : ix C0 (b :: t) off = ix C0 t (off + 1) := ix_ws hb false t off
      rw [h, ih]
      simp only [skipWs, hb, ite_true, List.length_cons]
      have := JsonSpecFuel.skipWs_length_le t
      congr 1; omega
    · simp [skipWs, hb]

theorem skipWs_head {l t : List UInt8} {b : UInt8} (h : skipWs l = b :: t) :
    isWhitespace b = false := by
  induction l with
  | nil => simp [skipWs] at h
  | cons c l ih =>
    simp only [skipWs] at h
    split at h
    · exact ih h
    · rename_i hc; cases h; simpa using hc

theorem ix_nil_iff (l : List UInt8) (off : Nat) : ix C0 l off = [] ↔ skipWs l = [] := by
  rw [ix_skipWs]
  constructor
  · intro h
    match hs : skipWs l with
    | [] => rfl
    | b :: t =>
      rw [hs, ix_C0_nonws (skipWs_head hs)] at h; cases h
  · intro h; rw [h]; simp [ix]

/-! ## Strings -/

/-- The content of a string as Stage 1 sees it: no unescaped quote, and no trailing lone
    backslash (a backslash escapes the byte after it). -/
def strTok : List UInt8 → Bool
  | [] => true
  | [b] => b != 0x22 && b != 0x5c
  | b :: x :: t => if b == 0x22 then false else if b == 0x5c then strTok t else strTok (x :: t)

theorem strTok_cons_plain {b : UInt8} (h1 : b ≠ 0x22) (h2 : b ≠ 0x5c) (c : List UInt8) :
    strTok (b :: c) = strTok c := by
  cases c with
  | nil => simp [strTok, h1, h2]
  | cons x t => simp [strTok, h1, h2]

theorem strTok_bs (x : UInt8) (c : List UInt8) : strTok (0x5c :: x :: c) = strTok c := by
  simp [strTok]

theorem ix_S1_plain {b : UInt8} (h1 : b ≠ 0x22) (h2 : b ≠ 0x5c) (t : List UInt8) (off : Nat) :
    ix S1 (b :: t) off = ix S1 t (off + 1) := by
  have h3 : (b == 0x22) = false := by simp [h1]
  have h4 : (b == 0x5c) = false := by simp [h2]
  simp [ix, stage1StepGlobal, S1, h3, h4]

theorem ix_S1_bs (x : UInt8) (t : List UInt8) (off : Nat) :
    ix S1 (0x5c :: x :: t) off = ix S1 t (off + 2) := by
  simp [ix, stage1StepGlobal, S1]

theorem ix_S1_bs_nil (off : Nat) : ix S1 [0x5c] off = [] := by
  simp [ix, stage1StepGlobal, S1]

theorem ix_S1_quote (t : List UInt8) (off : Nat) :
    ix S1 (0x22 :: t) off = off :: ix C0 t (off + 1) := by
  simp [ix, stage1StepGlobal, S1, C0]

theorem ix_str_fwd : ∀ (c r : List UInt8) (off : Nat), strTok c = true →
    ix S1 (c ++ 0x22 :: r) off = (off + c.length) :: ix C0 r (off + c.length + 1)
  | [], r, off, _ => by simp [ix_S1_quote]
  | [b], r, off, h => by
    simp only [strTok, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [List.cons_append, List.nil_append, List.length_singleton]
    rw [ix_S1_plain h.1 h.2, ix_S1_quote]
  | b :: x :: t, r, off, h => by
    by_cases h1 : b = 0x22
    · subst h1; simp [strTok] at h
    by_cases h2 : b = 0x5c
    · subst h2
      rw [strTok_bs] at h
      simp only [List.cons_append, List.length_cons]
      rw [ix_S1_bs, ix_str_fwd t r (off + 2) h,
        show off + 2 + t.length = off + (t.length + 1 + 1) by omega]
    · rw [strTok_cons_plain h1 h2] at h
      simp only [List.cons_append, List.length_cons]
      rw [ix_S1_plain h1 h2, ← List.cons_append, ix_str_fwd (x :: t) r (off + 1) h]
      simp only [List.length_cons]
      rw [show off + 1 + (t.length + 1) = off + (t.length + 1 + 1) by omega]

theorem ix_str_bwd : ∀ (l : List UInt8) (off q : Nat) (rest : List Nat),
    ix S1 l off = q :: rest →
    ∃ c r, l = c ++ 0x22 :: r ∧ strTok c = true ∧ q = off + c.length ∧ rest = ix C0 r (q + 1)
  | [], off, q, rest, h => by simp [ix] at h
  | [b], off, q, rest, h => by
    by_cases h1 : b = 0x22
    · subst h1
      rw [ix_S1_quote] at h
      cases h
      exact ⟨[], [], rfl, rfl, by simp, rfl⟩
    by_cases h2 : b = 0x5c
    · subst h2; rw [ix_S1_bs_nil] at h; cases h
    · rw [ix_S1_plain h1 h2] at h; simp [ix] at h
  | b :: x :: t, off, q, rest, h => by
    by_cases h1 : b = 0x22
    · subst h1
      rw [ix_S1_quote] at h
      cases h
      exact ⟨[], x :: t, rfl, rfl, by simp, rfl⟩
    by_cases h2 : b = 0x5c
    · subst h2
      rw [ix_S1_bs] at h
      obtain ⟨c, r, hl, hc, hq, hr⟩ := ix_str_bwd t (off + 2) q rest h
      refine ⟨0x5c :: x :: c, r, by simp [hl], by rw [strTok_bs]; exact hc, ?_, hr⟩
      simp only [List.length_cons]; omega
    · rw [ix_S1_plain h1 h2] at h
      obtain ⟨c, r, hl, hc, hq, hr⟩ := ix_str_bwd (x :: t) (off + 1) q rest h
      refine ⟨b :: c, r, by simp [hl], by rw [strTok_cons_plain h1 h2]; exact hc, ?_, hr⟩
      simp only [List.length_cons]; omega

/-- At a token boundary, a non-whitespace byte `b` is emitted, and the state after it is: in a
    string for a quote, `C0` for a structural character, `P1` for a scalar byte. -/
theorem ix_C0_nonws_cases {b : UInt8} (hb : isWhitespace b = false) (t : List UInt8) (off : Nat) :
    ∃ rest, ix C0 (b :: t) off = off :: rest ∧
      (b = 0x22 → rest = ix S1 t (off + 1)) ∧
      (isStructuralOp b = true → rest = ix C0 t (off + 1)) ∧
      (scalarByte b = true → rest = ix P1 t (off + 1)) := by
  refine ⟨_, ix_C0_nonws hb t off, ?_, ?_, ?_⟩
  · intro h; subst h; simp [stage1StepGlobal, C0, S1]
  · intro h
    have h1 : b ≠ 0x22 := by intro e; subst e; simp [isStructuralOp] at h
    have h2 : (b == 0x5c) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; intro e; subst e; simp [isStructuralOp] at h
    simp [stage1StepGlobal, C0, h1, h2, h]
  · intro h
    have := ix_scalar_start h t off
    rw [ix_C0_nonws hb] at this
    exact (List.cons.inj this).2

end SimdJson.Proofs.ModelCorrect
