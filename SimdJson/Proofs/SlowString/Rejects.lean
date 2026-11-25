import SimdJson.Proofs.ModelCorrect.Numbers

/-!
# A JSON text does not end inside a string (as Stage 1 sees it)

Every successful parse (`parseValue`, `parseElements`, `parseMembers`) consumes a stretch of
bytes that takes the Stage 1 scanner from a state outside a string and not escaped to another
such state. Hence on a JSON text the scanner ends outside a string.
-/

namespace SimdJson.Proofs.SlowString

open SimdJson.Spec SimdJson.Proofs.ModelCorrect SimdJson.Proofs.Stage1Compose

/-- The scanner state after the bytes `l`. -/
def fin (st : Stage1State) (l : List UInt8) : Stage1State :=
  l.foldl (fun s b => (stage1StepGlobal s b).2) st

/-- Outside a string and not escaped. -/
def Good (st : Stage1State) : Prop := st.inString = false ∧ st.escaped = false

/-- A stretch that keeps the scanner `Good`. -/
def GoodSeg (c : List UInt8) : Prop := ∀ st, Good st → Good (fin st c)

/-- `r` is what is left of `s` after a `GoodSeg` stretch. -/
def Seg (s r : List UInt8) : Prop := ∃ c, s = c ++ r ∧ GoodSeg c

theorem fin_append (st : Stage1State) (a b : List UInt8) : fin st (a ++ b) = fin (fin st a) b := by
  simp [fin, List.foldl_append]

theorem seg_refl (s : List UInt8) : Seg s s := ⟨[], rfl, fun _ h => h⟩

theorem seg_trans {a b c : List UInt8} (h1 : Seg a b) (h2 : Seg b c) : Seg a c := by
  obtain ⟨x, rfl, hx⟩ := h1
  obtain ⟨y, rfl, hy⟩ := h2
  exact ⟨x ++ y, by simp, fun st h => by rw [fin_append]; exact hy _ (hx _ h)⟩

theorem good_step_plain {st : Stage1State} {b : UInt8} (h : Good st) (h1 : b ≠ 0x22)
    (h2 : b ≠ 0x5c) : Good (stage1StepGlobal st b).2 := by
  obtain ⟨s1, s2, s3⟩ := st
  obtain ⟨e1, e2⟩ := h
  simp only at e1 e2; subst e1; subst e2
  have h1' : (b == 0x22) = false := by simpa using h1
  have h2' : (b == 0x5c) = false := by simpa using h2
  simp only [stage1StepGlobal, h1', h2', Bool.false_and, Bool.and_false, Bool.false_eq_true,
    ite_false]
  split <;> (try split) <;> exact ⟨rfl, rfl⟩

theorem seg_plain (s : List UInt8) :
    ∀ c, (∀ x ∈ c, x ≠ 0x22 ∧ x ≠ 0x5c) → Seg (c ++ s) s := by
  intro c hc
  refine ⟨c, rfl, ?_⟩
  induction c with
  | nil => exact fun _ h => h
  | cons b t ih =>
    intro st h
    have hb := hc b (by simp)
    show Good (fin (stage1StepGlobal st b).2 t)
    exact ih (fun x hx => hc x (by simp [hx])) _ (good_step_plain h hb.1 hb.2)

theorem seg_cons {b : UInt8} (t : List UInt8) (h1 : b ≠ 0x22) (h2 : b ≠ 0x5c) : Seg (b :: t) t :=
  seg_plain t [b] (by simp [h1, h2])

theorem skipWs_split' (l : List UInt8) :
    ∃ w, l = w ++ skipWs l ∧ ∀ x ∈ w, isWhitespace x = true := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons b t ih =>
    by_cases hb : isWhitespace b = true
    · obtain ⟨w, hw, hall⟩ := ih
      refine ⟨b :: w, ?_, ?_⟩
      · simp only [skipWs, hb, ite_true, List.cons_append]; rw [← hw]
      · intro x hx; simp at hx; rcases hx with rfl | hx; exact hb; exact hall x hx
    · exact ⟨[], by simp [skipWs, hb], by simp⟩

theorem seg_skipWs (l : List UInt8) : Seg l (skipWs l) := by
  obtain ⟨w, hw, hall⟩ := skipWs_split' l
  have := seg_plain (skipWs l) w (fun x hx => by
    have := hall x hx
    rw [isWhitespace_iff] at this
    rcases this with rfl | rfl | rfl | rfl <;> decide)
  rwa [← hw] at this

/-! ## Strings -/

theorem fin_S1_strTok : ∀ c : List UInt8, strTok c = true → fin S1 c = S1
  | [], _ => rfl
  | [b], h => by
    simp only [strTok, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have h1' : (b == 0x22) = false := by simpa using h.1
    have h2' : (b == 0x5c) = false := by simpa using h.2
    simp [fin, stage1StepGlobal, S1, h1', h2']
  | b :: x :: t, h => by
    by_cases h1 : b = 0x22
    · subst h1; simp [strTok] at h
    by_cases h2 : b = 0x5c
    · subst h2
      rw [strTok_bs] at h
      have : fin S1 (0x5c :: x :: t) = fin S1 t := by
        simp [fin, stage1StepGlobal, S1]
      rw [this]; exact fin_S1_strTok t h
    · rw [strTok_cons_plain h1 h2] at h
      have h1' : (b == 0x22) = false := by simpa using h1
      have h2' : (b == 0x5c) = false := by simpa using h2
      have : fin S1 (b :: x :: t) = fin S1 (x :: t) := by
        simp [fin, stage1StepGlobal, S1, h1', h2']
      rw [this]; exact fin_S1_strTok (x :: t) h

theorem seg_str {t k r : List UInt8} (h : parseStringBody t = some (k, r)) :
    Seg (0x22 :: t) r := by
  obtain ⟨c, rfl, hc, -⟩ := psb_acc t k r h
  refine ⟨0x22 :: (c ++ [0x22]), by simp, ?_⟩
  intro st hst
  obtain ⟨s1, s2, s3⟩ := st
  obtain ⟨e1, e2⟩ := hst
  simp only at e1 e2; subst e1; subst e2
  have h0 : fin ⟨false, false, s3⟩ [0x22] = S1 := by simp [fin, stage1StepGlobal, S1]
  rw [show (0x22 :: (c ++ [0x22]) : List UInt8) = [0x22] ++ c ++ [0x22] by simp, fin_append,
    fin_append, h0, fin_S1_strTok c hc]
  simp [fin, stage1StepGlobal, S1, Good]

/-! ## Numbers and literals -/

theorem parseNumber_run {s r : List UInt8} {n : JsonNumber} (h : parseNumber s = some (n, r)) :
    ∃ x, s = x ++ r ∧ ∀ c ∈ x, SimdJson.Model.Stage2.isNumberChar c = true := by
  have hsplit := List.takeWhile_append_dropWhile (p := SimdJson.Model.Stage2.isNumberChar) (l := s)
  rw [← hsplit, parseNumber_append _ _ (noNumHead_dropWhile _)] at h
  obtain ⟨⟨n', rr⟩, hn', he'⟩ := Option.map_eq_some_iff.1 h
  simp only [Prod.mk.injEq] at he'
  obtain ⟨rfl, rfl⟩ := he'
  obtain ⟨x, hx⟩ := parseNumber_suffix hn'
  refine ⟨x, ?_, ?_⟩
  · rw [← List.append_assoc, hx, hsplit]
  · intro c hc
    have : c ∈ s.takeWhile SimdJson.Model.Stage2.isNumberChar := by rw [← hx]; simp [hc]
    exact mem_takeWhile_imp this

theorem seg_num {s r : List UInt8} {n : JsonNumber} (h : parseNumber s = some (n, r)) : Seg s r := by
  obtain ⟨x, rfl, hx⟩ := parseNumber_run h
  refine seg_plain r x (fun c hc => ?_)
  have := hx c hc
  constructor <;> (rintro rfl; revert this; decide)

theorem seg_lit {lit t r : List UInt8} (h : dropPrefix lit t = some r)
    (hl : ∀ x ∈ lit, x ≠ 0x22 ∧ x ≠ 0x5c) : Seg t r := by
  unfold dropPrefix at h
  split at h
  · rename_i hp; cases h
    obtain ⟨r', hr⟩ := List.isPrefixOf_iff_prefix.1 hp
    subst hr
    rw [List.drop_left]
    exact seg_plain r' lit hl
  · cases h

/-! ## Values -/

theorem seg_map_snd {α β : Type} {o : Option (α × List UInt8)} {g : α × List UInt8 → β}
    {v : β} {r : List UInt8} (h : o.map (fun x => (g x, x.snd)) = some (v, r)) :
    ∃ a, o = some (a, r) := SimdJson.Proofs.JsonSpecFuel.map_snd h

theorem os {α β : Type} {o : Option (α × List UInt8)} {g : α × List UInt8 → β × List UInt8}
    {v : β} {r : List UInt8} (h : o.map g = some (v, r)) (hg : ∀ x, (g x).2 = x.2) :
    ∃ a, o = some (a, r) := by
  obtain ⟨⟨a, r'⟩, ho, he⟩ := Option.map_eq_some_iff.1 h
  have := hg (a, r'); rw [he] at this; simp only at this; subst this
  exact ⟨a, ho⟩

theorem seg_main : ∀ f : Nat,
    (∀ s v r, parseValue f s = some (v, r) → Seg s r) ∧
    (∀ s vs r, parseElements f s = some (vs, r) → Seg s r) ∧
    (∀ s ms r, parseMembers f s = some (ms, r) → Seg s r) := by
  intro f
  induction f with
  | zero => simp [parseValue, parseElements, parseMembers]
  | succ f ih =>
    obtain ⟨ihV, ihE, ihM⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro s v r h
      rcases s with _ | ⟨b, t⟩
      · simp [parseValue] at h
      simp only [parseValue] at h
      split at h
      · rename_i hb
        have hb : b = 0x7b := by simpa using hb
        subst hb
        refine seg_trans (seg_cons t (by decide) (by decide)) (seg_trans (seg_skipWs t) ?_)
        revert h; cases skipWs t with
        | nil => intro h; cases h
        | cons c rest' =>
          intro h; simp only at h
          split at h
          · rename_i hc; have hc : c = 0x7d := by simpa using hc
            subst hc; cases h; exact seg_cons _ (by decide) (by decide)
          · obtain ⟨_, ho⟩ := os h (fun _ => rfl); exact ihM _ _ _ ho
      split at h
      · rename_i hb
        have hb : b = 0x5b := by simpa using hb
        subst hb
        refine seg_trans (seg_cons t (by decide) (by decide)) (seg_trans (seg_skipWs t) ?_)
        revert h; cases skipWs t with
        | nil => intro h; cases h
        | cons c rest' =>
          intro h; simp only at h
          split at h
          · rename_i hc; have hc : c = 0x5d := by simpa using hc
            subst hc; cases h; exact seg_cons _ (by decide) (by decide)
          · obtain ⟨_, ho⟩ := os h (fun _ => rfl); exact ihE _ _ _ ho
      split at h
      · rename_i hb
        have hb : b = 0x22 := by simpa using hb
        subst hb
        obtain ⟨_, ho⟩ := os h (fun _ => rfl); exact seg_str ho
      split at h
      · rename_i hb
        have hb : b = 116 := by simpa using hb
        subst hb
        exact seg_trans (seg_cons t (by decide) (by decide))
          (seg_lit (SimdJson.Proofs.JsonSpecFuel.map_const h) (by decide))
      split at h
      · rename_i hb
        have hb : b = 102 := by simpa using hb
        subst hb
        exact seg_trans (seg_cons t (by decide) (by decide))
          (seg_lit (SimdJson.Proofs.JsonSpecFuel.map_const h) (by decide))
      split at h
      · rename_i hb
        have hb : b = 110 := by simpa using hb
        subst hb
        exact seg_trans (seg_cons t (by decide) (by decide))
          (seg_lit (SimdJson.Proofs.JsonSpecFuel.map_const h) (by decide))
      · obtain ⟨_, ho⟩ := os h (fun _ => rfl); exact seg_num ho
    · intro s vs r h
      simp only [parseElements] at h
      cases hv : parseValue f s with
      | none => simp [hv] at h
      | some p =>
        obtain ⟨v, s1⟩ := p
        rw [hv] at h; simp only at h
        refine seg_trans (ihV _ _ _ hv) (seg_trans (seg_skipWs s1) ?_)
        revert h; cases skipWs s1 with
        | nil => intro h; cases h
        | cons c rest =>
          intro h; simp only at h
          split at h
          · rename_i hc; have hc : c = 0x5d := by simpa using hc
            subst hc; cases h; exact seg_cons _ (by decide) (by decide)
          · split at h
            · rename_i hc; have hc : c = 0x2c := by simpa using hc
              subst hc
              obtain ⟨_, ho⟩ := os h (fun _ => rfl)
              exact seg_trans (seg_cons _ (by decide) (by decide))
                (seg_trans (seg_skipWs rest) (ihE _ _ _ ho))
            · cases h
    · intro s ms r h
      rcases s with _ | ⟨q, t⟩
      · simp [parseMembers] at h
      simp only [parseMembers] at h
      split at h
      · cases h
      rename_i hq; have hq : q = 0x22 := by simpa using hq
      subst hq
      cases hs : parseStringBody t with
      | none => simp [hs] at h
      | some p =>
        obtain ⟨key, s1⟩ := p
        rw [hs] at h; simp only at h
        refine seg_trans (seg_str hs) (seg_trans (seg_skipWs s1) ?_)
        revert h; cases skipWs s1 with
        | nil => intro h; cases h
        | cons c rest =>
          intro h; simp only at h
          split at h
          · cases h
          rename_i hc; have hc : c = 0x3a := by simpa using hc
          subst hc
          refine seg_trans (seg_cons _ (by decide) (by decide)) (seg_trans (seg_skipWs rest) ?_)
          cases hv : parseValue f (skipWs rest) with
          | none => simp [hv] at h
          | some p =>
            obtain ⟨v, s2⟩ := p
            rw [hv] at h; simp only at h
            refine seg_trans (ihV _ _ _ hv) (seg_trans (seg_skipWs s2) ?_)
            revert h; cases skipWs s2 with
            | nil => intro h; cases h
            | cons d rest2 =>
              intro h; simp only at h
              split at h
              · rename_i hd; have hd : d = 0x7d := by simpa using hd
                subst hd; cases h; exact seg_cons _ (by decide) (by decide)
              · split at h
                · rename_i hd; have hd : d = 0x2c := by simpa using hd
                  subst hd
                  obtain ⟨_, ho⟩ := os h (fun _ => rfl)
                  exact seg_trans (seg_cons _ (by decide) (by decide))
                    (seg_trans (seg_skipWs rest2) (ihM _ _ _ ho))
                · cases h

/-! ## The scanner on a JSON text -/

theorem stateAt_eq_fin (g : Nat → UInt8) (st : Stage1State) :
    ∀ n, stateAt g st n = fin st ((List.range n).map g)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, fin_append, ← stateAt_eq_fin g st n]
    rfl

theorem unclosed_eq (input : ByteArray) :
    (stage1IndexGlobal input).unclosedString = (fin {} input.data.toList).inString := by
  rw [stage1IndexGlobal_eq_scan]
  simp only
  rw [stateAt_eq_fin, map_get_range]

/-- **A text that ends inside a string, as Stage 1 sees it, is not a JSON text.** -/
theorem stage1_rejects_core (input : ByteArray) :
    (stage1IndexGlobal input).unclosedString = true → SimdJson.Spec.parseJson input = none := by
  intro hu
  cases hp : parseJson input with
  | none => rfl
  | some v =>
    obtain ⟨-, fuel, rest, hv, hw⟩ := (SimdJson.Proofs.JsonSpecFuel.parseJson_eq_some_iff input v).1 hp
    have h1 := seg_trans (seg_skipWs input.data.toList)
      (seg_trans ((seg_main fuel).1 _ _ _ hv) (seg_skipWs rest))
    rw [hw] at h1
    obtain ⟨c, hc, hg⟩ := h1
    rw [List.append_nil] at hc
    have := hg {} ⟨rfl, rfl⟩
    rw [← hc] at this
    have h2 := this.1
    rw [← unclosed_eq, hu] at h2
    cases h2

end SimdJson.Proofs.SlowString
