import SimdJson.Spec.Json

namespace SimdJson.Proofs.JsonSpecFuel

open SimdJson.Spec

theorem skipWs_length_le (s : List UInt8) : (skipWs s).length ≤ s.length := by
  induction s with
  | nil => simp [skipWs]
  | cons b t ih =>
    simp only [skipWs]
    split <;> simp <;> omega

theorem takeDigits_length (s : List UInt8) :
    (takeDigits s).1.length + (takeDigits s).2.length = s.length := by
  induction s with
  | nil => simp [takeDigits]
  | cons b t ih =>
    simp only [takeDigits]
    split <;> simp <;> omega

theorem dropPrefix_length {l s r : List UInt8} (h : dropPrefix l s = some r) :
    r.length ≤ s.length := by
  unfold dropPrefix at h
  split at h
  · cases h; simp
  · cases h

theorem parseFraction_length {s d r : List UInt8} (h : parseFraction s = some (d, r)) :
    r.length ≤ s.length := by
  unfold parseFraction at h
  split at h
  · rename_i b rest
    split at h
    · have := takeDigits_length rest
      generalize takeDigits rest = p at h this
      obtain ⟨p1, p2⟩ := p
      simp only at h this
      split at h
      · cases h
      · cases h; simp; omega
    · cases h; simp
  · cases h; simp

theorem parseExponent_length {s r : List UInt8} {e : Int} (h : parseExponent s = some (e, r)) :
    r.length ≤ s.length := by
  unfold parseExponent at h
  split at h
  · rename_i b rest
    split at h
    · rcases rest with _ | ⟨c, rest'⟩
      · have := takeDigits_length []
        simp only at h; split at h <;> simp at h <;> simp_all
      · have := takeDigits_length rest'; have := takeDigits_length (c :: rest')
        simp only at h
        (repeat' split at h) <;> simp at h <;> (try obtain ⟨-, rfl⟩ := h) <;>
          (try obtain ⟨-, -, rfl⟩ := h) <;> simp only [List.length_cons] at * <;> omega
    · cases h; simp
  · cases h; simp

theorem parseNumber_length {s r : List UInt8} {n : JsonNumber} (h : parseNumber s = some (n, r)) :
    r.length < s.length := by
  unfold parseNumber at h
  rcases s with _ | ⟨b, t⟩
  · simp [takeDigits] at h
  · have h1 := takeDigits_length t
    have h2 := takeDigits_length (b :: t)
    simp only at h
    (repeat' split at h) <;> (try cases h)
    all_goals
      rename_i hd _ _ _ _ hf _ _ hb he
      have e1 := parseExponent_length he
      have e2 := parseFraction_length hf
      have e3 := congrArg List.length hd
      simp only [hb, ite_true, ite_false, Bool.false_eq_true, List.length_cons] at e2 e3 h1 h2 ⊢
      omega

theorem parseStringBody_length : ∀ {s c r : List UInt8}, parseStringBody s = some (c, r) →
    r.length < s.length := by
  intro s c r h
  fun_induction parseStringBody s generalizing c r <;>
    simp_all [prependDecoded] <;>
    (obtain ⟨a, h1, -⟩ := h; rename_i ih; have := ih h1; omega)

theorem map_snd {α β : Type} {o : Option (α × List UInt8)} {g : α × List UInt8 → β}
    {v : β} {r : List UInt8} (h : o.map (fun x => (g x, x.snd)) = some (v, r)) :
    ∃ a, o = some (a, r) := by
  cases o with
  | none => cases h
  | some p => simp at h; exact ⟨p.1, by simp [← h.2]⟩

theorem map_const {β : Type} {o : Option (List UInt8)} {c : β}
    {v : β} {r : List UInt8} (h : o.map (fun x => (c, x)) = some (v, r)) : o = some r := by
  cases o with
  | none => cases h
  | some p => simp at h; simp [h.2]

theorem skipWs_eq_cons_le {X R : List UInt8} {c : UInt8} (h : skipWs X = c :: R) :
    R.length + 1 ≤ X.length := by
  have := skipWs_length_le X
  rw [h] at this
  simpa using this

theorem lengths : ∀ f : Nat,
    (∀ s v r, parseValue f s = some (v, r) → r.length < s.length) ∧
    (∀ s vs r, parseElements f s = some (vs, r) → r.length < s.length) ∧
    (∀ s ms r, parseMembers f s = some (ms, r) → r.length < s.length) := by
  intro f
  induction f with
  | zero => simp [parseValue, parseElements, parseMembers]
  | succ f ih =>
    obtain ⟨ihV, ihE, ihM⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro s v r h
      rcases s with _ | ⟨b, t⟩
      · simp [parseValue] at h
      have ht := skipWs_length_le t
      simp only [parseValue] at h
      (repeat' split at h) <;> (try cases h)
      all_goals first
        | (rename_i _ _ _ hw; have := skipWs_eq_cons_le hw; simp; omega)
        | (rename_i _ _ _ hw _; obtain ⟨_, ho⟩ := map_snd h; have := ihM _ _ _ ho
           have := skipWs_eq_cons_le hw; simp only [List.length_cons] at *; omega)
        | (rename_i _ _ _ hw _; obtain ⟨_, ho⟩ := map_snd h; have := ihE _ _ _ ho
           have := skipWs_eq_cons_le hw; simp only [List.length_cons] at *; omega)
        | (obtain ⟨_, ho⟩ := map_snd h; have := parseStringBody_length ho; simp; omega)
        | (have ho := map_const h; have := dropPrefix_length ho; simp; omega)
        | (obtain ⟨_, ho⟩ := map_snd h; exact parseNumber_length ho)
    · intro s v r h
      simp only [parseElements] at h
      (repeat' split at h) <;> (try cases h)
      · rename_i hv _ _ _ hw
        have := ihV _ _ _ hv; have := skipWs_eq_cons_le hw; omega
      · rename_i hv _ _ R hw _ _
        obtain ⟨_, ho⟩ := map_snd h
        have := ihE _ _ _ ho; have := ihV _ _ _ hv; have := skipWs_eq_cons_le hw
        have := skipWs_length_le R; omega
    · intro s v r h
      rcases s with _ | ⟨b, t⟩
      · simp [parseMembers] at h
      simp only [parseMembers] at h
      (repeat' split at h) <;> (try cases h)
      · rename_i hs _ _ R hw1 _ _ _ _ hv _ _ _ hw2
        have := parseStringBody_length hs; have := skipWs_eq_cons_le hw1
        have := skipWs_length_le R; have := ihV _ _ _ hv; have := skipWs_eq_cons_le hw2
        simp; omega
      · rename_i hs _ _ R hw1 _ _ _ _ hv _ _ R2 hw2 _ _
        obtain ⟨_, ho⟩ := map_snd h
        have := parseStringBody_length hs; have := skipWs_eq_cons_le hw1
        have := skipWs_length_le R; have := ihV _ _ _ hv; have := skipWs_eq_cons_le hw2
        have := skipWs_length_le R2; have := ihM _ _ _ ho
        simp; omega

/-- The core induction: a successful parse stays successful (with the same result) at any larger
fuel, and also at any fuel that covers twice the consumed length (plus one for the list parsers). -/
theorem fuel_main : ∀ f : Nat,
    (∀ s v r, parseValue f s = some (v, r) → ∀ g, (f ≤ g ∨ 2 * s.length ≤ g + 2 * r.length) →
      parseValue g s = some (v, r)) ∧
    (∀ s vs r, parseElements f s = some (vs, r) →
      ∀ g, (f ≤ g ∨ 2 * s.length ≤ g + 1 + 2 * r.length) → parseElements g s = some (vs, r)) ∧
    (∀ s ms r, parseMembers f s = some (ms, r) →
      ∀ g, (f ≤ g ∨ 2 * s.length ≤ g + 1 + 2 * r.length) → parseMembers g s = some (ms, r)) := by
  intro f
  induction f with
  | zero => simp [parseValue, parseElements, parseMembers]
  | succ f ih =>
    obtain ⟨ihV, ihE, ihM⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro s v r h g hg
      have hlen := (lengths (f + 1)).1 s v r h
      rcases s with _ | ⟨b, t⟩
      · simp [parseValue] at h
      obtain _ | g' := g
      · exfalso; simp only [List.length_cons] at hg hlen; omega
      have ht := skipWs_length_le t
      simp only [parseValue] at h ⊢
      (repeat' split at h) <;> (try cases h)
      all_goals first
        | (clear ihV ihE ihM; simp only [*, ↓reduceIte, Bool.false_eq_true]; done)
        | (rename_i _ _ _ hw _; obtain ⟨a, ho⟩ := map_snd h
           have key := ihM _ _ _ ho g'
             (by have := skipWs_eq_cons_le hw; simp only [List.length_cons] at *; omega)
           rw [ho] at h; clear ihV ihE ihM; simp only [*, ↓reduceIte, Bool.false_eq_true]; done)
        | (rename_i _ _ _ hw _; obtain ⟨a, ho⟩ := map_snd h
           have key := ihE _ _ _ ho g'
             (by have := skipWs_eq_cons_le hw; simp only [List.length_cons] at *; omega)
           rw [ho] at h; clear ihV ihE ihM; simp only [*, ↓reduceIte, Bool.false_eq_true]; done)
    · intro s vs r h g hg
      have hlen := (lengths (f + 1)).2.1 s vs r h
      obtain _ | g' := g
      · exfalso; omega
      simp only [parseElements] at h ⊢
      (repeat' split at h) <;> (try cases h)
      · rename_i hv _ _ _ hw
        have key := ihV _ _ _ hv g' (by have := skipWs_eq_cons_le hw; omega)
        clear ihV ihE ihM; simp only [*, ↓reduceIte]
      · rename_i hv _ _ R hw _ _
        obtain ⟨a, ho⟩ := map_snd h
        have := (lengths f).1 _ _ _ hv; have := skipWs_eq_cons_le hw
        have := skipWs_length_le R; have := (lengths f).2.1 _ _ _ ho
        have key := ihV _ _ _ hv g' (by omega)
        have key2 := ihE _ _ _ ho g' (by omega)
        rw [ho] at h
        clear ihV ihE ihM; simp only [*, ↓reduceIte, Bool.false_eq_true]
    · intro s ms r h g hg
      have hlen := (lengths (f + 1)).2.2 s ms r h
      rcases s with _ | ⟨q, t⟩
      · simp [parseMembers] at h
      obtain _ | g' := g
      · exfalso; simp only [List.length_cons] at hg hlen; omega
      simp only [parseMembers] at h ⊢
      (repeat' split at h) <;> (try cases h)
      · rename_i hs _ _ R hw1 _ _ _ _ hv _ _ _ hw2
        have := parseStringBody_length hs; have := skipWs_eq_cons_le hw1
        have := skipWs_length_le R; have := skipWs_eq_cons_le hw2
        have key := ihV _ _ _ hv g' (by simp only [List.length_cons] at *; omega)
        clear ihV ihE ihM; simp only [*, ↓reduceIte, Bool.false_eq_true]
      · rename_i hs _ _ R hw1 _ _ _ _ hv _ _ R2 hw2 _ _
        obtain ⟨a, ho⟩ := map_snd h
        have := parseStringBody_length hs; have := skipWs_eq_cons_le hw1
        have := skipWs_length_le R; have := (lengths f).1 _ _ _ hv
        have := skipWs_eq_cons_le hw2
        have := skipWs_length_le R2; have := (lengths f).2.2 _ _ _ ho
        have key := ihV _ _ _ hv g' (by simp only [List.length_cons] at *; omega)
        have key2 := ihM _ _ _ ho g' (by simp only [List.length_cons] at *; omega)
        rw [ho] at h
        clear ihV ihE ihM; simp only [*, ↓reduceIte, Bool.false_eq_true]

/-! ## Exported statements -/

/-- Every successful `parseValue` consumes input. -/
theorem parseValue_length {f : Nat} {s rest : List UInt8} {v : Json}
    (h : parseValue f s = some (v, rest)) : rest.length < s.length :=
  (lengths f).1 s v rest h

theorem parseElements_length {f : Nat} {s rest : List UInt8} {vs : List Json}
    (h : parseElements f s = some (vs, rest)) : rest.length < s.length :=
  (lengths f).2.1 s vs rest h

theorem parseMembers_length {f : Nat} {s rest : List UInt8} {ms : List (List UInt8 × Json)}
    (h : parseMembers f s = some (ms, rest)) : rest.length < s.length :=
  (lengths f).2.2 s ms rest h

/-- Monotonicity in fuel. -/
theorem parseValue_mono {f f' : Nat} {s : List UInt8} {r : Json × List UInt8}
    (h : parseValue f s = some r) (hf : f ≤ f') : parseValue f' s = some r :=
  (fuel_main f).1 s r.1 r.2 h f' (Or.inl hf)

theorem parseElements_mono {f f' : Nat} {s : List UInt8} {r : List Json × List UInt8}
    (h : parseElements f s = some r) (hf : f ≤ f') : parseElements f' s = some r :=
  (fuel_main f).2.1 s r.1 r.2 h f' (Or.inl hf)

theorem parseMembers_mono {f f' : Nat} {s : List UInt8}
    {r : List (List UInt8 × Json) × List UInt8}
    (h : parseMembers f s = some r) (hf : f ≤ f') : parseMembers f' s = some r :=
  (fuel_main f).2.2 s r.1 r.2 h f' (Or.inl hf)

/-- Any fuel covering twice the consumed length suffices. -/
theorem parseValue_of_consumed {f f' : Nat} {s rest : List UInt8} {v : Json}
    (h : parseValue f s = some (v, rest)) (hf : 2 * s.length ≤ f' + 2 * rest.length) :
    parseValue f' s = some (v, rest) :=
  (fuel_main f).1 s v rest h f' (Or.inr hf)

theorem parseElements_of_consumed {f f' : Nat} {s rest : List UInt8} {vs : List Json}
    (h : parseElements f s = some (vs, rest)) (hf : 2 * s.length ≤ f' + 1 + 2 * rest.length) :
    parseElements f' s = some (vs, rest) :=
  (fuel_main f).2.1 s vs rest h f' (Or.inr hf)

theorem parseMembers_of_consumed {f f' : Nat} {s rest : List UInt8}
    {ms : List (List UInt8 × Json)}
    (h : parseMembers f s = some (ms, rest)) (hf : 2 * s.length ≤ f' + 1 + 2 * rest.length) :
    parseMembers f' s = some (ms, rest) :=
  (fuel_main f).2.2 s ms rest h f' (Or.inr hf)

/-- Sufficiency of the budget: if any fuel parses `s`, `parseFuel n` does for every `n ≥ |s|`. -/
theorem parseValue_parseFuel_of_le {f n : Nat} {s : List UInt8} {r : Json × List UInt8}
    (h : parseValue f s = some r) (hn : s.length ≤ n) : parseValue (parseFuel n) s = some r :=
  parseValue_of_consumed (rest := r.2) h (by unfold parseFuel; omega)

theorem parseValue_parseFuel {f : Nat} {s : List UInt8} {r : Json × List UInt8}
    (h : parseValue f s = some r) : parseValue (parseFuel s.length) s = some r :=
  parseValue_parseFuel_of_le h (Nat.le_refl _)

theorem parseElements_parseFuel {f : Nat} {s : List UInt8} {r : List Json × List UInt8}
    (h : parseElements f s = some r) : parseElements (parseFuel s.length) s = some r :=
  parseElements_of_consumed (rest := r.2) h (by unfold parseFuel; omega)

theorem parseMembers_parseFuel {f : Nat} {s : List UInt8}
    {r : List (List UInt8 × Json) × List UInt8}
    (h : parseMembers f s = some r) : parseMembers (parseFuel s.length) s = some r :=
  parseMembers_of_consumed (rest := r.2) h (by unfold parseFuel; omega)

/-- The fuel-free characterization of `parseJson`. -/
theorem parseJson_eq_some_iff (input : ByteArray) (v : Json) :
    parseJson input = some v ↔
      isValidUtf8 input = true ∧
      ∃ (fuel : Nat) (rest : List UInt8),
        parseValue fuel (skipWs input.data.toList) = some (v, rest) ∧ skipWs rest = [] := by
  constructor
  · intro h
    unfold parseJson at h
    split at h
    · rename_i hu
      refine ⟨hu, ?_⟩
      split at h
      · rename_i value rest hp
        split at h
        · rename_i hw
          cases h
          exact ⟨_, rest, hp, List.isEmpty_iff.mp hw⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨hu, fuel, rest, hp, hw⟩
    have hlen : (skipWs input.data.toList).length ≤ input.size := by
      have := skipWs_length_le input.data.toList
      rw [Array.length_toList] at this
      exact this
    have := parseValue_parseFuel_of_le hp hlen
    simp [parseJson, hu, this, hw]

/-- The fuel-free characterization of `isValidJson`. -/
theorem isValidJson_iff (input : ByteArray) :
    isValidJson input = true ↔
      isValidUtf8 input = true ∧
      ∃ (fuel : Nat) (v : Json) (rest : List UInt8),
        parseValue fuel (skipWs input.data.toList) = some (v, rest) ∧ skipWs rest = [] := by
  unfold isValidJson
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨hu, fuel, rest, hp, hw⟩ := (parseJson_eq_some_iff input v).mp hv
    exact ⟨hu, fuel, v, rest, hp, hw⟩
  · rintro ⟨hu, fuel, v, rest, hp, hw⟩
    exact ⟨v, (parseJson_eq_some_iff input v).mpr ⟨hu, fuel, rest, hp, hw⟩⟩

end SimdJson.Proofs.JsonSpecFuel
