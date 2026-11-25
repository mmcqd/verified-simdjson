import SimdJson.Proofs.Fb.Capacity

/-!
# Exact fallback assembly: the pure facts the chain needs

The scan's digits are decimal digits with a non-zero first one; its exponent is small; the
trimmed digits are `exactFallback`'s; the bounds `FbRoundStatement` asks for.
-/

namespace SimdJson.Stage2

open SimdJson.Spec
open SimdJson.Model.Stage2 (Input byte fbInt fbFrac fbParse fbTrim expDigits digitVal
  exactFallback bigRound signBit)

/-- Decimal digits, the first one non-zero. -/
def FaOk (digs : List Nat) : Prop := (∀ d ∈ digs, d < 10) ∧ ∀ x l, digs = x :: l → 0 < x

theorem faOk_nil : FaOk [] := ⟨fun _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem faOk_snoc {digs : List Nat} {d : Nat} (h : FaOk digs) (hd : d < 10)
    (h0 : digs = [] → 0 < d) : FaOk (digs ++ [d]) := by
  refine ⟨fun x hx => ?_, fun x l hxl => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact h.1 x hx
    · subst hx; exact hd
  · cases digs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hxl
      rw [← hxl.1]; exact h0 rfl
    | cons y m =>
      simp only [List.cons_append, List.cons.injEq] at hxl
      rw [← hxl.1]; exact h.2 y m rfl

theorem faOk_dropLast {digs : List Nat} (h : FaOk digs) : FaOk digs.dropLast := by
  refine ⟨fun x hx => h.1 x (List.dropLast_subset _ hx), fun x l hxl => ?_⟩
  cases digs with
  | nil => simp at hxl
  | cons y m =>
    cases m with
    | nil => simp at hxl
    | cons z m' =>
      simp only [List.dropLast_cons₂, List.cons.injEq] at hxl
      rw [← hxl.1]; exact h.2 y _ rfl

theorem faOk_dec {digs : List Nat} (h : FaOk digs) : FbDec digs := by
  intro j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact h.1 _ (List.getElem_mem hj)

theorem fa_fbInt (inp : Input) : ∀ (n i : Nat) (digs : List Nat) (trunc : Bool) (fe : Int),
    FaOk digs → FaOk (fbInt inp n i digs trunc fe).2.1 ∧ fe ≤ (fbInt inp n i digs trunc fe).2.2.2 ∧
      (fbInt inp n i digs trunc fe).2.2.2 ≤ fe + n := by
  intro n
  induction n with
  | zero => intro i digs trunc fe h; simp [fbInt, h]
  | succ n ih =>
    intro i digs trunc fe h
    rw [fbInt]
    split
    · rename_i hc
      have hd : digitVal (byte inp i) < 10 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact fb_digitVal_lt _ hc.2
      dsimp only
      split
      · have := ih (i + 1) digs trunc fe h; exact ⟨this.1, by omega, by omega⟩
      · rename_i h1
        split
        · refine (fun H => ⟨H.1, H.2.1, by omega⟩) (ih (i + 1) _ trunc fe (faOk_snoc h hd ?_))
          intro he; subst he
          simp only [List.isEmpty_nil, Bool.true_and, beq_iff_eq] at h1; omega
        · have := ih (i + 1) digs (trunc || digitVal (byte inp i) != 0) (fe + 1) h
          exact ⟨this.1, by omega, by omega⟩
    · simp only [h, true_and]; omega

theorem fa_fbFrac (inp : Input) : ∀ (n i : Nat) (digs : List Nat) (trunc : Bool) (fe : Int),
    FaOk digs → FaOk (fbFrac inp n i digs trunc fe).2.1 ∧
      fe - n ≤ (fbFrac inp n i digs trunc fe).2.2.2 ∧ (fbFrac inp n i digs trunc fe).2.2.2 ≤ fe := by
  intro n
  induction n with
  | zero => intro i digs trunc fe h; simp [fbFrac, h]
  | succ n ih =>
    intro i digs trunc fe h
    rw [fbFrac]
    split
    · rename_i hc
      have hd : digitVal (byte inp i) < 10 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact fb_digitVal_lt _ hc.2
      dsimp only
      split
      · have h' : FaOk (if (digitVal (byte inp i) == 0) = true then [] else [digitVal (byte inp i)]) := by
          split
          · exact faOk_nil
          · rename_i h0
            have := faOk_snoc faOk_nil hd (fun _ => by simp only [beq_iff_eq] at h0; omega)
            simpa using this
        have := ih (i + 1) _ trunc (fe - 1) h'; exact ⟨this.1, by omega, by omega⟩
      · rename_i h1
        split
        · refine (fun H => ⟨H.1, by omega, by omega⟩) (ih (i + 1) _ trunc (fe - 1) (faOk_snoc h hd ?_))
          intro he; subst he; simp at h1
        · have := ih (i + 1) digs (trunc || digitVal (byte inp i) != 0) fe h
          exact ⟨this.1, by omega, by omega⟩
    · simp only [h, true_and]; omega

theorem fa_ten16 : (10 : Nat) ^ 16 = 10000000000000000 := by decide +kernel

/-- **The scan's result**: decimal digits with a non-zero first one, and a small exponent. -/
theorem fa_parse (inp : Input) (p : Nat) (hsz : inp.bytes.size < 2 ^ 31) :
    FaOk (fbParse inp p).1 ∧ -2 ^ 61 < (fbParse inp p).2.2 ∧ (fbParse inp p).2.2 < 2 ^ 61 := by
  have hsz' : inp.bytes.size < 2147483648 := hsz
  unfold fbParse
  dsimp only
  have hI := fa_fbInt inp (inp.bytes.size - (if byte inp p == 0x2d then p + 1 else p))
    (if byte inp p == 0x2d then p + 1 else p) [] false 0 faOk_nil
  generalize fbInt inp (inp.bytes.size - (if byte inp p == 0x2d then p + 1 else p))
    (if byte inp p == 0x2d then p + 1 else p) [] false 0 = r at hI ⊢
  obtain ⟨i, digs, trunc, fe⟩ := r
  dsimp only at hI ⊢
  have hfe1 : 0 ≤ fe := by omega
  have hfe2 : fe ≤ 2147483648 := by omega
  split
  · exact ⟨hI.1, by dsimp only; omega, by dsimp only; omega⟩
  · have hF : FaOk (if byte inp i == 0x2e then fbFrac inp (inp.bytes.size - (i + 1)) (i + 1) digs
          trunc fe else (i, digs, trunc, fe)).2.1 ∧
        fe - 2147483648 ≤ (if byte inp i == 0x2e then fbFrac inp (inp.bytes.size - (i + 1)) (i + 1)
          digs trunc fe else (i, digs, trunc, fe)).2.2.2 ∧
        (if byte inp i == 0x2e then fbFrac inp (inp.bytes.size - (i + 1)) (i + 1) digs trunc fe
          else (i, digs, trunc, fe)).2.2.2 ≤ fe := by
      split
      · have := fa_fbFrac inp (inp.bytes.size - (i + 1)) (i + 1) digs trunc fe hI.1
        exact ⟨this.1, by omega, by omega⟩
      · exact ⟨hI.1, by dsimp only; omega, by dsimp only; omega⟩
    generalize (if byte inp i == 0x2e then fbFrac inp (inp.bytes.size - (i + 1)) (i + 1) digs
      trunc fe else (i, digs, trunc, fe)) = r2 at hF ⊢
    obtain ⟨j, digs2, trunc2, fe2⟩ := r2
    dsimp only at hF ⊢
    split
    · exact ⟨hF.1, by dsimp only; omega, by dsimp only; omega⟩
    · split
      · exact ⟨hF.1, by dsimp only; omega, by dsimp only; omega⟩
      · split
        · exact ⟨hF.1, by dsimp only; omega, by dsimp only; omega⟩
        · have ha := expDigits_lt inp (inp.bytes.size -
            (if SimdJson.Model.Stage2.isSignChar (byte inp (j + 1)) then j + 2 else j + 1))
            (if SimdJson.Model.Stage2.isSignChar (byte inp (j + 1)) then j + 2 else j + 1) 0
            (by rw [fa_ten16]; omega)
          rw [fa_ten16] at ha
          refine ⟨hF.1, ?_, ?_⟩ <;> dsimp only <;> split <;> omega

/-! ## Sticky digit and trim -/

theorem faOk_sticky {digs : List Nat} (trunc : Bool) (fe : Int) (h : FaOk digs) (hne : digs ≠ []) :
    FaOk (fbSticky digs trunc fe).1 := by
  unfold fbSticky
  cases trunc
  · exact h
  · exact faOk_snoc h (by omega) (fun h' => absurd h' hne)

theorem faOk_trim : ∀ (n : Nat) (digs : List Nat) (fe : Int), FaOk digs →
    FaOk (fbTrim n digs fe).1 := by
  intro n
  induction n with
  | zero => intro digs fe h; exact h
  | succ n ih =>
    intro digs fe h
    simp only [fbTrim]
    split
    · exact ih _ _ (faOk_dropLast h)
    · exact h

theorem faOk_trimmed {digs : List Nat} (trunc : Bool) (fe : Int) (h : FaOk digs)
    (hne : digs ≠ []) : FaOk (fbTrimmed digs trunc fe).1 :=
  faOk_trim _ _ _ (faOk_sticky trunc fe h hne)

/-- A non-empty digit list with a non-zero first digit has a positive value. -/
theorem fa_val_pos {digs : List Nat} (h : FaOk digs) (hne : 0 < digs.length) : 0 < fbVal digs := by
  cases digs with
  | nil => simp at hne
  | cons x l =>
    rw [fbVal_cons]
    have hx := h.2 x l rfl
    have : 0 < x * 10 ^ l.length := Nat.mul_pos hx (Nat.pow_pos (by omega))
    omega

/-! ## The bounds `FbRoundStatement` asks for -/

theorem fa_val_lt {digs : List Nat} (h : FaOk digs) : fbVal digs < 10 ^ digs.length :=
  fbVal_lt digs h.1

theorem fa_n_lt (n len : Nat) (hn : n < 10 ^ len) (hlen : len ≤ 769) : n < 10 ^ 769 :=
  Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hlen)

theorem fa_value_bound (n len : Nat) (fe : Int) (hn : n < 10 ^ len) (hs : fe + len - 1 ≤ 309) :
    n * 10 ^ fe.toNat < 10 ^ 310 * 10 ^ (-fe).toNat := by
  have h1 : n * 10 ^ fe.toNat < 10 ^ len * 10 ^ fe.toNat :=
    Nat.mul_lt_mul_of_pos_right hn (Nat.pow_pos (by omega))
  have h2 : 10 ^ len * 10 ^ fe.toNat ≤ 10 ^ 310 * 10 ^ (-fe).toNat := by
    rw [← Nat.pow_add, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.lt_of_lt_of_le h1 h2

theorem fa_cap (n len : Nat) (fe : Int) (hn : n < 10 ^ len) (hlen : len ≤ 769)
    (hs : fe + len - 1 ≤ 309) : n * 5 ^ fe.toNat < 2 ^ 2816 := by
  by_cases hfe : 0 ≤ fe
  · exact fb_cap_lt _ 1030 (fb_capN n len fe hn hs hfe) (by omega)
  · have h0 : fe.toNat = 0 := by omega
    rw [h0, Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_trans (fa_n_lt n len hn hlen) fb_pow10_769

/-- `bigRound`'s bits fit below the sign bit. -/
theorem fa_bigRound_lt (n : Nat) (e : Int) (bits : Nat) (h : bigRound n e = some bits) :
    bits < 2 ^ 63 := by
  have h52 : (2 : Nat) ^ 52 = 4503599627370496 := by decide +kernel
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := by decide +kernel
  rw [h63]
  unfold bigRound at h
  extract_lets N D s below eb at h
  split at h
  · cases h
  split at h
  · injection h with h; omega
  split at h
  · split at h
    · cases h
    · injection h with h; rename_i hx; rw [← h, h52]; omega
  split at h
  · injection h with h; rename_i hx; rw [h52] at hx; omega
  split at h
  · cases h
  · injection h with h; rename_i hx; rw [← h, h52]; omega

/-! ## `exactFallback` in the vocabulary of the chain -/

theorem fa_exact_eq (inp : Input) (p : Nat) (digs : List Nat) (trunc : Bool) (fe : Int)
    (h : fbParse inp p = (digs, trunc, fe)) :
    exactFallback inp p =
      if digs.isEmpty then some (UInt64.ofNat (signBit (byte inp p == 0x2d)))
      else if 309 < (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 then none
      else if (fbTrimmed digs trunc fe).2 + (fbTrimmed digs trunc fe).1.length - 1 < -325 then
        some (UInt64.ofNat (signBit (byte inp p == 0x2d)))
      else (bigRound (fbVal (fbTrimmed digs trunc fe).1) (fbTrimmed digs trunc fe).2).map
        (fun bits => UInt64.ofNat (signBit (byte inp p == 0x2d) + bits)) := by
  rw [exactFallback, h]
  cases trunc <;> rfl

end SimdJson.Stage2
