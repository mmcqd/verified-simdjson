import SimdJson.Model.Stage2Number

/-!
# The exact fallback's digit scans

`fbInt`, `fbFrac` and `expDigits` all read digit bytes from a position until a non-digit or the
end of the input. `scan_gen` relates such a loop to the specification's `takeDigits` on
`numberRun`: the loop consumes exactly the digits `takeDigits` splits off, and its state is a
left fold of a one-digit step over them. `Inv` is what the digit steps of `fbInt`/`fbFrac`
maintain: the kept digits `K`, the count `g` of dropped digits and their value `r` describe the
value `v` of all digits read so far as `v = K · 10^g + r`, `r < 10^g`, with `trunc ↔ r ≠ 0`.
-/

namespace SimdJson.Proofs.Fallback

open SimdJson.Spec SimdJson.Model.Stage2

/-! ## `numberRun` -/

theorem numberRun_at (inp : Input) (i : Nat) (h : i < inp.bytes.size) :
    numberRun inp (inp.bytes.size - i) i =
      if isNumberChar (byte inp i) then
        byte inp i :: numberRun inp (inp.bytes.size - (i + 1)) (i + 1)
      else [] := by
  rw [show inp.bytes.size - i = (inp.bytes.size - (i + 1)) + 1 by omega]
  simp [numberRun, h]

theorem numberRun_end (inp : Input) (i : Nat) (h : inp.bytes.size ≤ i) :
    numberRun inp (inp.bytes.size - i) i = [] := by
  rw [show inp.bytes.size - i = 0 by omega]; rfl

theorem digit_numberChar {b : UInt8} (h : isDigit b = true) : isNumberChar b = true := by
  simp [isNumberChar, h]

theorem digitVal_lt {b : UInt8} (h : isDigit b = true) : digitVal b < 10 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.2
  unfold digitVal
  have : b.toNat ≤ 0x39 := by
    have := UInt8.le_iff_toNat_le.1 h1
    simpa using this
  omega

/-! ## A generic digit loop -/

theorem scan_gen {σ : Type} (inp : Input) (step : σ → Nat → σ) (G : Nat → Nat → σ → Nat × σ)
    (h0 : ∀ i s, G 0 i s = (i, s))
    (hs : ∀ fuel i s, G (fuel + 1) i s =
      if i < inp.bytes.size && isDigit (byte inp i) then
        G fuel (i + 1) (step s (digitVal (byte inp i)))
      else (i, s)) :
    ∀ fuel i s, i ≤ inp.bytes.size → inp.bytes.size ≤ i + fuel →
      ∃ ds, takeDigits (numberRun inp fuel i) =
          (ds, numberRun inp (fuel - ds.length) (i + ds.length)) ∧
        (∀ b ∈ ds, isDigit b = true) ∧ i + ds.length ≤ inp.bytes.size ∧
        G fuel i s = (i + ds.length, (ds.map digitVal).foldl step s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i s hi h
    exact ⟨[], by simp [numberRun, takeDigits], by simp, by simp; omega, by simp [h0]⟩
  | succ fuel ih =>
    intro i s hi h
    rw [hs]
    by_cases hc : i < inp.bytes.size ∧ isDigit (byte inp i) = true
    · obtain ⟨ds, h1, h2, h3, h4⟩ := ih (i + 1) (step s (digitVal (byte inp i))) (by omega) (by omega)
      refine ⟨byte inp i :: ds, ?_, ?_, ?_, ?_⟩
      · simp only [numberRun, hc.1, digit_numberChar hc.2, decide_true, Bool.and_self,
          if_true, takeDigits, hc.2, h1, List.length_cons]
        rw [show fuel + 1 - (ds.length + 1) = fuel - ds.length by omega,
          show i + (ds.length + 1) = i + 1 + ds.length by omega]
      · intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hc.2
        · exact h2 b hb
      · simp only [List.length_cons]; omega
      · simp only [hc.1, hc.2, decide_true, Bool.and_self, if_true, h4, List.map_cons,
          List.foldl_cons, List.length_cons]
        rw [show i + 1 + ds.length = i + (ds.length + 1) by omega]
    · have hc' : (decide (i < inp.bytes.size) && isDigit (byte inp i)) = false := by
        by_cases h1 : i < inp.bytes.size
        · simp only [h1, decide_true, Bool.true_and]
          simpa using fun h2 => hc ⟨h1, h2⟩
        · simp [h1]
      refine ⟨[], ?_, by simp, by simp; omega, ?_⟩
      · simp only [List.length_nil, Nat.sub_zero, Nat.add_zero]
        unfold numberRun
        split
        · rename_i hn
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
          have : isDigit (byte inp i) = false := by
            cases hd : isDigit (byte inp i)
            · rfl
            · exact absurd ⟨hn.1, hd⟩ hc
          simp [takeDigits, this]
        · rfl
      · simp only [hc', Bool.false_eq_true, if_false, List.length_nil, Nat.add_zero,
          List.map_nil, List.foldl_nil]


/-! ## The three loops as folds -/

/-- The fallback's digit state: kept digits, whether a dropped digit was non-zero, exponent. -/
abbrev St := List Nat × Bool × Int

/-- One integer digit of `fbInt`. -/
def stepI (s : St) (d : Nat) : St :=
  if s.1.isEmpty && d == 0 then s
  else if s.1.length < 768 then (s.1 ++ [d], s.2.1, s.2.2)
  else (s.1, s.2.1 || d != 0, s.2.2 + 1)

/-- One fraction digit of `fbFrac`. -/
def stepF (s : St) (d : Nat) : St :=
  if s.1.isEmpty then ((if d == 0 then [] else [d]), s.2.1, s.2.2 - 1)
  else if s.1.length < 768 then (s.1 ++ [d], s.2.1, s.2.2 - 1)
  else (s.1, s.2.1 || d != 0, s.2.2)

/-- One exponent digit of `expDigits`. -/
def stepE (a d : Nat) : Nat := if a < 10 ^ 15 then a * 10 + d else a

theorem scan_int (inp : Input) (fuel i : Nat) (s : St) (hi : i ≤ inp.bytes.size)
    (h : inp.bytes.size ≤ i + fuel) :
    ∃ ds, takeDigits (numberRun inp fuel i) =
        (ds, numberRun inp (fuel - ds.length) (i + ds.length)) ∧
      (∀ b ∈ ds, isDigit b = true) ∧ i + ds.length ≤ inp.bytes.size ∧
      fbInt inp fuel i s.1 s.2.1 s.2.2 = (i + ds.length, (ds.map digitVal).foldl stepI s) := by
  refine scan_gen inp stepI (fun fuel i s => fbInt inp fuel i s.1 s.2.1 s.2.2)
    (fun i s => rfl) ?_ fuel i s hi h
  intro fuel i s
  obtain ⟨digs, trunc, fe⟩ := s
  simp only [fbInt, stepI]
  split
  · split <;> (try split) <;> simp_all
  · rfl

theorem scan_frac (inp : Input) (fuel i : Nat) (s : St) (hi : i ≤ inp.bytes.size)
    (h : inp.bytes.size ≤ i + fuel) :
    ∃ ds, takeDigits (numberRun inp fuel i) =
        (ds, numberRun inp (fuel - ds.length) (i + ds.length)) ∧
      (∀ b ∈ ds, isDigit b = true) ∧ i + ds.length ≤ inp.bytes.size ∧
      fbFrac inp fuel i s.1 s.2.1 s.2.2 = (i + ds.length, (ds.map digitVal).foldl stepF s) := by
  refine scan_gen inp stepF (fun fuel i s => fbFrac inp fuel i s.1 s.2.1 s.2.2)
    (fun i s => rfl) ?_ fuel i s hi h
  intro fuel i s
  obtain ⟨digs, trunc, fe⟩ := s
  simp only [fbFrac, stepF]
  split
  · split <;> (try split) <;> simp_all
  · rfl

theorem scan_exp (inp : Input) (fuel i a : Nat) (hi : i ≤ inp.bytes.size)
    (h : inp.bytes.size ≤ i + fuel) :
    ∃ ds, takeDigits (numberRun inp fuel i) =
        (ds, numberRun inp (fuel - ds.length) (i + ds.length)) ∧
      (∀ b ∈ ds, isDigit b = true) ∧ i + ds.length ≤ inp.bytes.size ∧
      expDigits inp fuel i a = (i + ds.length, (ds.map digitVal).foldl stepE a) := by
  refine scan_gen inp stepE (fun fuel i a => expDigits inp fuel i a)
    (fun i s => rfl) ?_ fuel i a hi h
  intro fuel i a
  rfl

/-! ## Values of digit lists -/

/-- Value of a list of digits, most significant first (the model's fold). -/
def val (L : List Nat) : Nat := L.foldl (fun acc d => acc * 10 + d) 0

theorem val_snoc (L : List Nat) (d : Nat) : val (L ++ [d]) = val L * 10 + d := by
  simp [val, List.foldl_append]

theorem foldl_val (L : List Nat) (v : Nat) :
    L.foldl (fun acc d => acc * 10 + d) v = v * 10 ^ L.length + val L := by
  induction L generalizing v with
  | nil => simp [val]
  | cons d L ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h2 : val (d :: L) = d * 10 ^ L.length + val L := by
      simp only [val, List.foldl_cons]; rw [Nat.zero_mul, Nat.zero_add]; exact ih d
    rw [ih (v * 10 + d), h2, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10]
    omega

theorem decimalValue_eq (ds : List UInt8) : decimalValue ds = val (ds.map digitVal) := by
  unfold decimalValue val
  rw [List.foldl_map]
  congr 1
  funext acc d
  rw [Nat.mul_comm]; rfl

/-! ## The invariant of the digit steps -/

/-- After reading digits of value `v`, `f` of them after the point, `cnt` in all. -/
def Inv (v f cnt : Nat) (s : St) : Prop :=
  ∃ g r : Nat, v = val s.1 * 10 ^ g + r ∧ r < 10 ^ g ∧ s.2.1 = decide (r ≠ 0) ∧
    s.2.2 = (g : Int) - f ∧ s.1.length ≤ 768 ∧ (s.1.length < 768 → g = 0) ∧
    (s.1 = [] → v = 0) ∧ (s.1 ≠ [] → 10 ^ (s.1.length - 1) ≤ val s.1) ∧
    val s.1 < 10 ^ s.1.length ∧ s.1.length + g ≤ cnt

theorem inv_init : Inv 0 0 0 ([], false, 0) :=
  ⟨0, 0, by simp [val], by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp [val], by simp⟩

/-- The non-zero test of the dropped part after one more dropped digit. -/
theorem trunc_step (r d : Nat) : (decide (r ≠ 0) || d != 0) = decide (r * 10 + d ≠ 0) := by
  by_cases h1 : r = 0 <;> by_cases h2 : d = 0 <;> simp [h1, h2] <;> omega

/-- Appending a digit to the kept digits. -/
theorem keep_step {L : List Nat} {d : Nat} (hd : d < 10) (hne : L = [] → d ≠ 0)
    (hlo : L ≠ [] → 10 ^ (L.length - 1) ≤ val L) (hhi : val L < 10 ^ L.length) :
    10 ^ ((L ++ [d]).length - 1) ≤ val (L ++ [d]) ∧ val (L ++ [d]) < 10 ^ (L ++ [d]).length := by
  rw [val_snoc]
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_sub_cancel,
    Nat.pow_succ]
  constructor
  · by_cases hL : L = []
    · subst hL; have := hne rfl; simp [val] <;> omega
    · have h1 := hlo hL
      have hp : 10 ^ L.length = 10 ^ (L.length - 1) * 10 := by
        rw [← Nat.pow_succ]; congr 1
        have : L.length ≠ 0 := fun h => hL (List.eq_nil_of_length_eq_zero h)
        omega
      omega
  · omega

theorem inv_stepI {v cnt d : Nat} {s : St} (hd : d < 10) (h : Inv v 0 cnt s) :
    Inv (v * 10 + d) 0 (cnt + 1) (stepI s d) := by
  obtain ⟨digs, trunc, fe⟩ := s
  obtain ⟨g, r, hv, hr, ht, hfe, hl1, hl2, hz, hlo, hhi, hc⟩ := h
  simp only at hv hr ht hfe hl1 hl2 hz hlo hhi hc
  unfold stepI
  simp only
  by_cases c1 : (digs.isEmpty && d == 0) = true
  · simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at c1
    obtain ⟨rfl, rfl⟩ := c1
    have hg : g = 0 := hl2 (by simp)
    subst hg
    have : r = 0 := by simp at hr <;> omega
    subst this
    refine ⟨0, 0, ?_, by simp, ht, hfe, hl1, fun _ => by simp, fun _ => ?_, fun h => ?_, hhi, ?_⟩
    · simp [val]; have := hz rfl; omega
    · have := hz rfl; omega
    · exact absurd rfl h
    · simp at hc ⊢
  · rw [if_neg c1]
    simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq, not_and] at c1
    by_cases c2 : digs.length < 768
    · rw [if_pos c2]
      have hg : g = 0 := hl2 c2
      subst hg
      have : r = 0 := by simp at hr <;> omega
      subst this
      obtain ⟨k1, k2⟩ := keep_step hd c1 hlo hhi
      refine ⟨0, 0, ?_, by simp, ht, hfe, ?_, fun _ => rfl, fun h => by simp at h, fun _ => k1,
        k2, ?_⟩
      · rw [val_snoc]; simp at hv ⊢ <;> omega
      · simp <;> omega
      · simp <;> omega
    · rw [if_neg c2]
      refine ⟨g + 1, r * 10 + d, ?_, ?_, ?_, ?_, hl1, fun h => absurd h c2, ?_, hlo, hhi, ?_⟩
      · rw [Nat.pow_succ, ← Nat.mul_assoc, hv]; simp only; rw [Nat.add_mul]; omega
      · rw [Nat.pow_succ]; omega
      · simp only; rw [ht, trunc_step]
      · simp only; rw [hfe]; omega
      · intro h; simp only at h; subst h; simp at c2
      · simp only; omega

theorem inv_stepF {v f cnt d : Nat} {s : St} (hd : d < 10) (h : Inv v f cnt s) :
    Inv (v * 10 + d) (f + 1) (cnt + 1) (stepF s d) := by
  obtain ⟨digs, trunc, fe⟩ := s
  obtain ⟨g, r, hv, hr, ht, hfe, hl1, hl2, hz, hlo, hhi, hc⟩ := h
  simp only at hv hr ht hfe hl1 hl2 hz hlo hhi hc
  unfold stepF
  simp only
  by_cases c1 : digs.isEmpty = true
  · rw [if_pos c1]
    simp only [List.isEmpty_iff] at c1
    subst c1
    have hg : g = 0 := hl2 (by simp)
    subst hg
    have : r = 0 := by simp at hr <;> omega
    subst this
    have hv0 := hz rfl
    by_cases hd0 : d = 0
    · subst hd0
      refine ⟨0, 0, by simp [val] <;> omega, by simp, ht, by simp at hfe ⊢ <;> omega, by simp,
        fun _ => rfl, fun _ => by omega, fun h => absurd rfl h, by simp [val], by simp <;> omega⟩
    · have e : (if (d == 0) = true then ([] : List Nat) else [d]) = [d] := by simp [hd0]
      rw [e]
      refine ⟨0, 0, by simp [val] <;> omega, by simp, ht, by simp at hfe ⊢ <;> omega, by simp,
        fun _ => rfl, fun h => by simp at h, fun _ => ?_, by simp [val] <;> omega, by simp <;> omega⟩
      simp [val] <;> omega
  · rw [if_neg c1]
    simp only [List.isEmpty_iff] at c1
    by_cases c2 : digs.length < 768
    · rw [if_pos c2]
      have hg : g = 0 := hl2 c2
      subst hg
      have : r = 0 := by simp at hr <;> omega
      subst this
      obtain ⟨k1, k2⟩ := keep_step hd (fun h => absurd h c1) hlo hhi
      refine ⟨0, 0, ?_, by simp, ht, ?_, ?_, fun _ => rfl, fun h => by simp at h, fun _ => k1,
        k2, ?_⟩
      · rw [val_snoc]; simp at hv ⊢ <;> omega
      · simp only; rw [hfe]; omega
      · simp <;> omega
      · simp <;> omega
    · rw [if_neg c2]
      refine ⟨g + 1, r * 10 + d, ?_, ?_, ?_, ?_, hl1, fun h => absurd h c2, ?_, hlo, hhi, ?_⟩
      · rw [Nat.pow_succ, ← Nat.mul_assoc, hv]; simp only; rw [Nat.add_mul]; omega
      · rw [Nat.pow_succ]; omega
      · simp only; rw [ht, trunc_step]
      · simp only; rw [hfe]; omega
      · intro h; exact absurd h c1
      · simp only; omega

theorem inv_foldI (L : List Nat) (hL : ∀ d ∈ L, d < 10) :
    ∀ (v cnt : Nat) (s : St), Inv v 0 cnt s →
      Inv (L.foldl (fun acc d => acc * 10 + d) v) 0 (cnt + L.length) (L.foldl stepI s) := by
  induction L with
  | nil => intro v cnt s h; simpa using h
  | cons d L ih =>
    intro v cnt s h
    simp only [List.foldl_cons, List.length_cons]
    rw [show cnt + (L.length + 1) = cnt + 1 + L.length by omega]
    exact ih (fun x hx => hL x (by simp [hx])) _ _ _ (inv_stepI (hL d (by simp)) h)

theorem inv_foldF (L : List Nat) (hL : ∀ d ∈ L, d < 10) :
    ∀ (v f cnt : Nat) (s : St), Inv v f cnt s →
      Inv (L.foldl (fun acc d => acc * 10 + d) v) (f + L.length) (cnt + L.length)
        (L.foldl stepF s) := by
  induction L with
  | nil => intro v f cnt s h; simpa using h
  | cons d L ih =>
    intro v f cnt s h
    simp only [List.foldl_cons, List.length_cons]
    rw [show cnt + (L.length + 1) = cnt + 1 + L.length by omega,
      show f + (L.length + 1) = f + 1 + L.length by omega]
    exact ih (fun x hx => hL x (by simp [hx])) _ _ _ _ (inv_stepF (hL d (by simp)) h)

/-- The clamped exponent: exact below `10^15`, and once clamped, both are at least `10^15`. -/
theorem exp_fold (L : List Nat) :
    ∀ (a T : Nat), (a = T ∨ (10 ^ 15 ≤ a ∧ 10 ^ 15 ≤ T)) →
      (L.foldl stepE a = L.foldl (fun acc d => acc * 10 + d) T ∨
        (10 ^ 15 ≤ L.foldl stepE a ∧ 10 ^ 15 ≤ L.foldl (fun acc d => acc * 10 + d) T)) := by
  induction L with
  | nil => intro a T h; simpa using h
  | cons d L ih =>
    intro a T h
    simp only [List.foldl_cons]
    apply ih
    unfold stepE
    split <;> omega

theorem digits_lt {ds : List UInt8} (h : ∀ b ∈ ds, isDigit b = true) :
    ∀ d ∈ ds.map digitVal, d < 10 := by
  intro d hd
  simp only [List.mem_map] at hd
  obtain ⟨b, hb, rfl⟩ := hd
  exact digitVal_lt (h b hb)

end SimdJson.Proofs.Fallback
