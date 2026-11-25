import SimdJson.Proofs.Stage1Math
import SimdJson.Exe.Headline

/-!
# The UTF-8 validator accepts exactly the encodings of scalar-value sequences

`SimdJson.Exe.utf8_iff : Utf8Statement`. The route: `Stage1Math.dfa_iff_isValidUtf8` turns
`isValidUtf8` into a fold of the 10-state DFA `dfaStep` over the byte list; this file shows the
DFA, started and ended in `.start`, accepts exactly `Grammar.Utf8`.
-/

namespace SimdJson.Proofs.Rfc.Utf8
open SimdJson.Spec SimdJson.Spec.Grammar SimdJson.Proofs.Stage1Math

-- The statement on a few cases (accepted encodings; rejected overlong, surrogate, too large,
-- lone continuation, truncated).
#guard ([0, 0x7F, 0x80, 0x7FF, 0x800, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF].map
  fun cp => isValidUtf8 ⟨(utf8Encode cp).toArray⟩) == List.replicate 10 true
#guard ([[0xC0, 0x80], [0xED, 0xA0, 0x80], [0xF4, 0x90, 0x80, 0x80], [0x80], [0xE2, 0x82]].map
  fun (l : List UInt8) => isValidUtf8 ⟨l.toArray⟩) == List.replicate 5 false

theorem toNat_toU8 (n : Nat) : n.toUInt8.toNat = n % 256 := by simp

theorem toU8_eq (n : Nat) (b : UInt8) (h : n % 256 = b.toNat) : n.toUInt8 = b := by
  apply UInt8.toNat_inj.mp
  simpa using h

/-! ## The DFA's steps, on `toNat` -/

theorem start_eq (b : UInt8) : dfaStep .start b =
    if b.toNat ≤ 0x7F then .start
    else if 0xC2 ≤ b.toNat ∧ b.toNat ≤ 0xDF then .cont1
    else if b.toNat = 0xE0 then .cont2_e0
    else if (0xE1 ≤ b.toNat ∧ b.toNat ≤ 0xEC) ∨ (0xEE ≤ b.toNat ∧ b.toNat ≤ 0xEF) then .cont2
    else if b.toNat = 0xED then .cont2_ed
    else if b.toNat = 0xF0 then .cont3_f0
    else if 0xF1 ≤ b.toNat ∧ b.toNat ≤ 0xF3 then .cont3
    else if b.toNat = 0xF4 then .cont3_f4
    else if b.toNat = 0xC0 ∨ b.toNat = 0xC1 ∨ 0xF5 ≤ b.toNat then .bad_lead
    else .err := by
  simp [dfaStep, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, or_assoc]

theorem cont1_eq (b : UInt8) :
    dfaStep .cont1 b = if 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF then .start else .err := by
  simp [dfaStep, UInt8.le_iff_toNat_le]
theorem cont2_eq (b : UInt8) :
    dfaStep .cont2 b = if 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF then .cont1 else .err := by
  simp [dfaStep, UInt8.le_iff_toNat_le]
theorem cont2_e0_eq (b : UInt8) :
    dfaStep .cont2_e0 b = if 0xA0 ≤ b.toNat ∧ b.toNat ≤ 0xBF then .cont1 else .err := by
  simp [dfaStep, UInt8.le_iff_toNat_le]
theorem cont2_ed_eq (b : UInt8) :
    dfaStep .cont2_ed b = if 0x80 ≤ b.toNat ∧ b.toNat ≤ 0x9F then .cont1 else .err := by
  simp [dfaStep, UInt8.le_iff_toNat_le]
theorem cont3_eq (b : UInt8) :
    dfaStep .cont3 b = if 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF then .cont2 else .err := by
  simp [dfaStep, UInt8.le_iff_toNat_le]
theorem cont3_f0_eq (b : UInt8) :
    dfaStep .cont3_f0 b = if 0x90 ≤ b.toNat ∧ b.toNat ≤ 0xBF then .cont2 else .err := by
  simp [dfaStep, UInt8.le_iff_toNat_le]
theorem cont3_f4_eq (b : UInt8) :
    dfaStep .cont3_f4 b = if 0x80 ≤ b.toNat ∧ b.toNat ≤ 0x8F then .cont2 else .err := by
  simp [dfaStep, UInt8.le_iff_toNat_le]

theorem fold_err (l : List UInt8) : l.foldl dfaStep .err = .err := by
  induction l with
  | nil => rfl
  | cons _ tl ih => exact ih

theorem fold_bad (l : List UInt8) : l.foldl dfaStep .bad_lead ≠ .start := by
  cases l with
  | nil => decide
  | cons _ tl =>
    rw [List.foldl_cons]
    change tl.foldl dfaStep .err ≠ .start
    rw [fold_err]
    decide

/-- A continuation state with one byte range `lo..hi` leading to `next`. -/
theorem take_cont {q next : Utf8Dfa} {lo hi : Nat}
    (hq : ∀ b : UInt8, dfaStep q b = if lo ≤ b.toNat ∧ b.toNat ≤ hi then next else .err)
    (hqs : q ≠ .start) {t : List UInt8} (h : t.foldl dfaStep q = .start) :
    ∃ b t', t = b :: t' ∧ lo ≤ b.toNat ∧ b.toNat ≤ hi ∧ t'.foldl dfaStep next = .start := by
  cases t with
  | nil => exact absurd h hqs
  | cons b t' =>
    rw [List.foldl_cons, hq] at h
    by_cases hr : lo ≤ b.toNat ∧ b.toNat ≤ hi
    · rw [ite_eq_left hr] at h
      exact ⟨b, t', rfl, hr.1, hr.2, h⟩
    · rw [ite_eq_right hr, fold_err] at h
      exact absurd h (by decide)

theorem step_of {q next : Utf8Dfa} {lo hi : Nat}
    (hq : ∀ b : UInt8, dfaStep q b = if lo ≤ b.toNat ∧ b.toNat ≤ hi then next else .err)
    {b : UInt8} (h1 : lo ≤ b.toNat) (h2 : b.toNat ≤ hi) : dfaStep q b = next := by
  rw [hq, ite_eq_left ⟨h1, h2⟩]

/-! ## Each scalar value's encoding is accepted -/

theorem encode_accepted (cp : Nat) (hcp : IsScalarValue cp) :
    (utf8Encode cp).foldl dfaStep .start = .start := by
  unfold IsScalarValue at hcp
  unfold utf8Encode
  by_cases h1 : cp < 0x80
  · rw [ite_eq_left h1, List.foldl_cons, List.foldl_nil, start_eq, toNat_toU8, ite_eq_left (by omega)]
  rw [ite_eq_right h1]
  by_cases h2 : cp < 0x800
  · rw [ite_eq_left h2]
    simp only [List.foldl_cons, List.foldl_nil, start_eq, toNat_toU8]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    exact step_of cont1_eq (by rw [toNat_toU8]; omega) (by rw [toNat_toU8]; omega)
  rw [ite_eq_right h2]
  by_cases h3 : cp < 0x10000
  · rw [ite_eq_left h3]
    simp only [List.foldl_cons, List.foldl_nil, start_eq, toNat_toU8]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases he0 : cp < 0x1000
    · rw [ite_eq_left (by omega), step_of cont2_e0_eq (by rw [toNat_toU8]; omega)
        (by rw [toNat_toU8]; omega)]
      exact step_of cont1_eq (by rw [toNat_toU8]; omega) (by rw [toNat_toU8]; omega)
    rw [ite_eq_right (by omega)]
    by_cases hed : 0xD000 ≤ cp ∧ cp < 0xE000
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), step_of cont2_ed_eq (by rw [toNat_toU8]; omega)
        (by rw [toNat_toU8]; omega)]
      exact step_of cont1_eq (by rw [toNat_toU8]; omega) (by rw [toNat_toU8]; omega)
    · rw [ite_eq_left (by omega), step_of cont2_eq (by rw [toNat_toU8]; omega)
        (by rw [toNat_toU8]; omega)]
      exact step_of cont1_eq (by rw [toNat_toU8]; omega) (by rw [toNat_toU8]; omega)
  rw [ite_eq_right h3]
  simp only [List.foldl_cons, List.foldl_nil, start_eq, toNat_toU8]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  by_cases hf0 : cp < 0x40000
  · rw [ite_eq_left (by omega), step_of cont3_f0_eq (by rw [toNat_toU8]; omega)
      (by rw [toNat_toU8]; omega), step_of cont2_eq (by rw [toNat_toU8]; omega)
      (by rw [toNat_toU8]; omega)]
    exact step_of cont1_eq (by rw [toNat_toU8]; omega) (by rw [toNat_toU8]; omega)
  rw [ite_eq_right (by omega)]
  by_cases hf4 : 0x100000 ≤ cp
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), step_of cont3_f4_eq (by rw [toNat_toU8]; omega)
      (by rw [toNat_toU8]; omega), step_of cont2_eq (by rw [toNat_toU8]; omega)
      (by rw [toNat_toU8]; omega)]
    exact step_of cont1_eq (by rw [toNat_toU8]; omega) (by rw [toNat_toU8]; omega)
  · rw [ite_eq_left (by omega), step_of cont3_eq (by rw [toNat_toU8]; omega)
      (by rw [toNat_toU8]; omega), step_of cont2_eq (by rw [toNat_toU8]; omega)
      (by rw [toNat_toU8]; omega)]
    exact step_of cont1_eq (by rw [toNat_toU8]; omega) (by rw [toNat_toU8]; omega)

theorem utf8_accepted (cps : List Nat) (h : ∀ cp ∈ cps, IsScalarValue cp) :
    (cps.flatMap utf8Encode).foldl dfaStep .start = .start := by
  induction cps with
  | nil => rfl
  | cons cp cps ih =>
    rw [List.flatMap_cons, List.foldl_append,
      encode_accepted cp (h cp List.mem_cons_self)]
    exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc))

/-! ## Each accepted sequence is the encoding of a scalar value -/

theorem enc1 (b0 : UInt8) (h0 : b0.toNat ≤ 0x7F) :
    IsScalarValue b0.toNat ∧ utf8Encode b0.toNat = [b0] := by
  refine ⟨Or.inl (by omega), ?_⟩
  unfold utf8Encode
  rw [ite_eq_left (by omega), toU8_eq _ b0 (by omega)]

theorem enc2 (b0 b1 : UInt8) (h0 : 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF)
    (h1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) :
    IsScalarValue ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80)) ∧
      utf8Encode ((b0.toNat - 0xC0) * 0x40 + (b1.toNat - 0x80)) = [b0, b1] := by
  refine ⟨Or.inl (by omega), ?_⟩
  unfold utf8Encode
  rw [ite_eq_right (by omega), ite_eq_left (by omega), toU8_eq _ b0 (by omega), toU8_eq _ b1 (by omega)]

theorem enc3 (b0 b1 b2 : UInt8) (h0 : 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF)
    (h1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) (h2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF)
    (hlo : 0x800 ≤ (b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))
    (hs : IsScalarValue
      ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))) :
    IsScalarValue ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80)) ∧
      utf8Encode ((b0.toNat - 0xE0) * 0x1000 + (b1.toNat - 0x80) * 0x40 + (b2.toNat - 0x80))
        = [b0, b1, b2] := by
  refine ⟨hs, ?_⟩
  unfold utf8Encode
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), toU8_eq _ b0 (by omega),
    toU8_eq _ b1 (by omega), toU8_eq _ b2 (by omega)]

theorem enc4 (b0 b1 b2 b3 : UInt8) (h0 : 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4)
    (h1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xBF) (h2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xBF)
    (h3 : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xBF)
    (hlo : 0x10000 ≤ (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
      (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80))
    (hhi : (b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
      (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80) < 0x110000) :
    IsScalarValue ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
      (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) ∧
      utf8Encode ((b0.toNat - 0xF0) * 0x40000 + (b1.toNat - 0x80) * 0x1000 +
        (b2.toNat - 0x80) * 0x40 + (b3.toNat - 0x80)) = [b0, b1, b2, b3] := by
  refine ⟨Or.inr ⟨by omega, hhi⟩, ?_⟩
  unfold utf8Encode
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), toU8_eq _ b0 (by omega),
    toU8_eq _ b1 (by omega), toU8_eq _ b2 (by omega), toU8_eq _ b3 (by omega)]

/-- Prepend one encoded scalar value to a `Utf8` list. -/
theorem utf8_cons {cp : Nat} {enc t : List UInt8} (hs : IsScalarValue cp)
    (he : utf8Encode cp = enc) (ht : Grammar.Utf8 t) : Grammar.Utf8 (enc ++ t) := by
  obtain ⟨cps, hcps, rfl⟩ := ht
  refine ⟨cp :: cps, ?_, ?_⟩
  · intro c hc
    cases hc with
    | head => exact hs
    | tail _ hc => exact hcps c hc
  · rw [List.flatMap_cons, he]

theorem accepted_utf8 : ∀ (n : Nat) (l : List UInt8), l.length ≤ n →
    l.foldl dfaStep .start = .start → Grammar.Utf8 l := by
  intro n
  induction n with
  | zero =>
    intro l hl _
    rw [List.length_eq_zero_iff.mp (show l.length = 0 by omega)]
    exact ⟨[], by simp, rfl⟩
  | succ n ih =>
    intro l hl h
    cases l with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons b0 t =>
      simp only [List.length_cons] at hl
      rw [List.foldl_cons, start_eq] at h
      split at h
      · obtain ⟨hs, he⟩ := enc1 b0 (by assumption)
        exact utf8_cons (t := t) hs he (ih t (by omega) h)
      split at h
      · obtain ⟨b1, t', rfl, l1, u1, h⟩ := take_cont cont1_eq (by decide) h
        obtain ⟨hs, he⟩ := enc2 b0 b1 (by assumption) ⟨l1, u1⟩
        exact utf8_cons (t := t') hs he (ih t' (by simp at hl; omega) h)
      split at h
      · obtain ⟨b1, t1, rfl, l1, u1, h⟩ := take_cont cont2_e0_eq (by decide) h
        obtain ⟨b2, t', rfl, l2, u2, h⟩ := take_cont cont1_eq (by decide) h
        obtain ⟨hs, he⟩ := enc3 b0 b1 b2 (by omega) ⟨by omega, u1⟩ ⟨l2, u2⟩ (by omega)
          (Or.inl (by omega))
        exact utf8_cons (t := t') hs he (ih t' (by simp at hl; omega) h)
      split at h
      · obtain ⟨b1, t1, rfl, l1, u1, h⟩ := take_cont cont2_eq (by decide) h
        obtain ⟨b2, t', rfl, l2, u2, h⟩ := take_cont cont1_eq (by decide) h
        obtain ⟨hs, he⟩ := enc3 b0 b1 b2 (by omega) ⟨l1, u1⟩ ⟨l2, u2⟩ (by omega) (by
          unfold IsScalarValue; omega)
        exact utf8_cons (t := t') hs he (ih t' (by simp at hl; omega) h)
      split at h
      · obtain ⟨b1, t1, rfl, l1, u1, h⟩ := take_cont cont2_ed_eq (by decide) h
        obtain ⟨b2, t', rfl, l2, u2, h⟩ := take_cont cont1_eq (by decide) h
        obtain ⟨hs, he⟩ := enc3 b0 b1 b2 (by omega) ⟨l1, by omega⟩ ⟨l2, u2⟩ (by omega)
          (Or.inl (by omega))
        exact utf8_cons (t := t') hs he (ih t' (by simp at hl; omega) h)
      split at h
      · obtain ⟨b1, t1, rfl, l1, u1, h⟩ := take_cont cont3_f0_eq (by decide) h
        obtain ⟨b2, t2, rfl, l2, u2, h⟩ := take_cont cont2_eq (by decide) h
        obtain ⟨b3, t', rfl, l3, u3, h⟩ := take_cont cont1_eq (by decide) h
        obtain ⟨hs, he⟩ := enc4 b0 b1 b2 b3 (by omega) ⟨by omega, u1⟩ ⟨l2, u2⟩ ⟨l3, u3⟩
          (by omega) (by omega)
        exact utf8_cons (t := t') hs he (ih t' (by simp at hl; omega) h)
      split at h
      · obtain ⟨b1, t1, rfl, l1, u1, h⟩ := take_cont cont3_eq (by decide) h
        obtain ⟨b2, t2, rfl, l2, u2, h⟩ := take_cont cont2_eq (by decide) h
        obtain ⟨b3, t', rfl, l3, u3, h⟩ := take_cont cont1_eq (by decide) h
        obtain ⟨hs, he⟩ := enc4 b0 b1 b2 b3 (by omega) ⟨l1, u1⟩ ⟨l2, u2⟩ ⟨l3, u3⟩
          (by omega) (by omega)
        exact utf8_cons (t := t') hs he (ih t' (by simp at hl; omega) h)
      split at h
      · obtain ⟨b1, t1, rfl, l1, u1, h⟩ := take_cont cont3_f4_eq (by decide) h
        obtain ⟨b2, t2, rfl, l2, u2, h⟩ := take_cont cont2_eq (by decide) h
        obtain ⟨b3, t', rfl, l3, u3, h⟩ := take_cont cont1_eq (by decide) h
        obtain ⟨hs, he⟩ := enc4 b0 b1 b2 b3 (by omega) ⟨l1, by omega⟩ ⟨l2, u2⟩ ⟨l3, u3⟩
          (by omega) (by omega)
        exact utf8_cons (t := t') hs he (ih t' (by simp at hl; omega) h)
      split at h
      · exact absurd h (fold_bad t)
      · rw [fold_err] at h
        exact absurd h (by decide)

theorem dfa_iff_utf8 (l : List UInt8) :
    l.foldl dfaStep .start = .start ↔ Grammar.Utf8 l := by
  constructor
  · exact accepted_utf8 l.length l (Nat.le_refl _)
  · rintro ⟨cps, hcps, rfl⟩
    exact utf8_accepted cps hcps

end SimdJson.Proofs.Rfc.Utf8

namespace SimdJson.Exe
open SimdJson.Spec

theorem utf8_iff : Utf8Statement := by
  intro input
  rw [← SimdJson.Proofs.Stage1Math.dfa_iff_isValidUtf8, decide_eq_true_iff]
  exact SimdJson.Proofs.Rfc.Utf8.dfa_iff_utf8 _

end SimdJson.Exe
