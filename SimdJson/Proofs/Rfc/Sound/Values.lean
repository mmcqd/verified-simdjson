import SimdJson.Proofs.Rfc.Sound.Lexical

/-!
# Grammar soundness: values, arrays and objects

The mutual lemma `values_spec`: what `parseValue` consumed derives its value by `Value`; what
`parseElements` consumed is the inside of an array followed by `ws ]`; what `parseMembers`
consumed is the inside of an object followed by `ws }`. The parser skips whitespace before and
after values, the grammar puts it inside `Structural`; the lemma regroups it.
-/

namespace SimdJson.Proofs.Rfc.Sound

open SimdJson.Spec SimdJson.Spec.Grammar

theorem dropPrefix_spec {l s r : List UInt8} (h : dropPrefix l s = some r) : s = l ++ r := by
  unfold dropPrefix at h
  by_cases hp : l.isPrefixOf s = true
  · simp only [hp, ite_true, Option.some.injEq] at h
    subst h
    exact (List.prefix_iff_eq_append.mp (List.isPrefixOf_iff_prefix.mp hp)).symm
  · simp [hp] at h

theorem map_eq_some {α β : Type} {o : Option α} {g : α → β} {y : β} (h : o.map g = some y) :
    ∃ a, o = some a ∧ g a = y := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, by simpa using h⟩

theorem structural_of {c : UInt8} {before after : List UInt8} (hb : Ws before) (ha : Ws after) :
    Structural c (before ++ c :: after) := ⟨before, after, hb, ha, rfl⟩

/-- What the value parsers consumed, by the grammar. -/
def ValuesSpec (f : Nat) : Prop :=
  (∀ s v r, parseValue f s = some (v, r) → ∃ t, s = t ++ r ∧ Value t v) ∧
  (∀ s vs r, parseElements f s = some (vs, r) →
    ∃ x xs first more close, vs = x :: xs ∧ s = first ++ more ++ close ++ r ∧
      Value first x ∧ MoreElements more xs ∧ Structural 0x5D close) ∧
  (∀ s ms r, parseMembers f s = some (ms, r) →
    ∃ k x xs name colon val more close, ms = (k, x) :: xs ∧
      s = name ++ colon ++ val ++ more ++ close ++ r ∧
      Str name k ∧ Structural 0x3A colon ∧ Value val x ∧ MoreMembers more xs ∧
      Structural 0x7D close)

theorem elements_step {f : Nat} (ih : ValuesSpec f) {s : List UInt8} {vs : List Json}
    {r : List UInt8} (h : parseElements (f + 1) s = some (vs, r)) :
    ∃ x xs first more close, vs = x :: xs ∧ s = first ++ more ++ close ++ r ∧
      Value first x ∧ MoreElements more xs ∧ Structural 0x5D close := by
  obtain ⟨ihV, ihE, -⟩ := ih
  simp only [parseElements] at h
  generalize hv : parseValue f s = ov at h
  rcases ov with _ | ⟨x, s1⟩
  · simp at h
  obtain ⟨t, hs, hV⟩ := ihV _ _ _ hv
  simp only at h
  obtain ⟨ws1, hws1, hs1⟩ := skipWs_split s1
  generalize hw : skipWs s1 = w at h hs1
  rcases w with _ | ⟨c, rest⟩
  · simp at h
  simp only at h
  by_cases hc : c = 0x5d
  · subst hc
    simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨x, [], t, [], ws1 ++ [0x5d], rfl, by simp [hs, hs1], hV, .nil,
      structural_of hws1 ws_nil⟩
  by_cases hc2 : c = 0x2c
  · subst hc2
    simp only [beq_iff_eq, hc, ite_false, beq_self_eq_true, ite_true] at h
    obtain ⟨⟨vs', r'⟩, ho, he⟩ := map_eq_some h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨x', xs', first', more', close, rfl, hs', hV', hM', hC⟩ := ihE _ _ _ ho
    obtain ⟨ws2, hws2, hrest⟩ := skipWs_split rest
    refine ⟨x, x' :: xs', t, (ws1 ++ 0x2c :: ws2) ++ first' ++ more', close, rfl, ?_, hV,
      .cons (structural_of hws1 hws2) hV' hM', hC⟩
    rw [hs, hs1, hrest, hs']
    simp
  · simp [hc, hc2] at h

theorem members_step {f : Nat} (ih : ValuesSpec f) {s : List UInt8}
    {ms : List (List UInt8 × Json)} {r : List UInt8} (h : parseMembers (f + 1) s = some (ms, r)) :
    ∃ k x xs name colon val more close, ms = (k, x) :: xs ∧
      s = name ++ colon ++ val ++ more ++ close ++ r ∧
      Str name k ∧ Structural 0x3A colon ∧ Value val x ∧ MoreMembers more xs ∧
      Structural 0x7D close := by
  obtain ⟨ihV, -, ihM⟩ := ih
  rcases s with _ | ⟨q, rest0⟩
  · simp [parseMembers] at h
  by_cases hq : q = 0x22
  · subst hq
    simp only [parseMembers, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
    generalize hsb : parseStringBody rest0 = osb at h
    rcases osb with _ | ⟨key, s2⟩
    · simp at h
    obtain ⟨body, hrest0, hch⟩ := parseStringBody_spec hsb
    simp only at h
    obtain ⟨ws1, hws1, hs2⟩ := skipWs_split s2
    generalize hw : skipWs s2 = w at h hs2
    rcases w with _ | ⟨c, rest3⟩
    · simp at h
    simp only at h
    by_cases hc : c = 0x3a
    · subst hc
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
      obtain ⟨ws2, hws2, hrest3⟩ := skipWs_split rest3
      generalize hv : parseValue f (skipWs rest3) = ov at h
      rcases ov with _ | ⟨x, s4⟩
      · simp at h
      obtain ⟨t, hs4, hV⟩ := ihV _ _ _ hv
      simp only at h
      obtain ⟨ws3, hws3, hs4'⟩ := skipWs_split s4
      generalize hw2 : skipWs s4 = w2 at h hs4'
      rcases w2 with _ | ⟨d, rest5⟩
      · simp at h
      simp only at h
      have hname : Str (0x22 :: (body ++ [0x22])) key := .mk hch
      have hcolon : Structural 0x3a (ws1 ++ 0x3a :: ws2) := structural_of hws1 hws2
      by_cases hd : d = 0x7d
      · subst hd
        simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨key, x, [], 0x22 :: (body ++ [0x22]), ws1 ++ 0x3a :: ws2, t, [],
          ws3 ++ [0x7d], rfl, ?_, hname, hcolon, hV, .nil, structural_of hws3 ws_nil⟩
        rw [hrest0, hs2, hrest3, hs4, hs4']
        simp
      by_cases hd2 : d = 0x2c
      · subst hd2
        simp only [beq_iff_eq, hd, ite_false, beq_self_eq_true, ite_true] at h
        obtain ⟨⟨ms', r'⟩, ho, he⟩ := map_eq_some h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨k', x', xs', name', colon', val', more', close, rfl, hs', hN', hC', hV', hM',
          hE⟩ := ihM _ _ _ ho
        obtain ⟨ws4, hws4, hrest5⟩ := skipWs_split rest5
        refine ⟨key, x, (k', x') :: xs', 0x22 :: (body ++ [0x22]), ws1 ++ 0x3a :: ws2, t,
          (ws3 ++ 0x2c :: ws4) ++ name' ++ colon' ++ val' ++ more', close, rfl, ?_, hname,
          hcolon, hV, .cons (structural_of hws3 hws4) hN' hC' hV' hM', hE⟩
        rw [hrest0, hs2, hrest3, hs4, hs4', hrest5, hs']
        simp
      · simp [hd, hd2] at h
    · simp [hc] at h
  · simp [parseMembers, hq] at h

theorem value_step {f : Nat} (ih : ValuesSpec f) {s : List UInt8} {v : Json}
    {r : List UInt8} (h : parseValue (f + 1) s = some (v, r)) : ∃ t, s = t ++ r ∧ Value t v := by
  obtain ⟨-, ihE, ihM⟩ := ih
  rcases s with _ | ⟨b, rest⟩
  · simp [parseValue] at h
  by_cases h1 : b = 0x7b
  · subst h1
    simp only [parseValue, beq_self_eq_true, ite_true] at h
    obtain ⟨ws, hws, hrest⟩ := skipWs_split rest
    generalize hw : skipWs rest = w at h hrest
    rcases w with _ | ⟨c, rest'⟩
    · simp at h
    simp only at h
    have hopen : Structural 0x7b ([] ++ 0x7b :: ws) := structural_of ws_nil hws
    by_cases hc : c = 0x7d
    · subst hc
      simp only [beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨([] ++ 0x7b :: ws) ++ [] ++ ([] ++ [0x7d]), by simp [hrest], ?_⟩
      exact Value.object hopen Members.none (structural_of ws_nil ws_nil)
    · simp only [beq_iff_eq, hc, ite_false] at h
      obtain ⟨⟨ms, r'⟩, ho, he⟩ := map_eq_some h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨k, x, xs, name, colon, val, more, close, rfl, hs, hN, hC, hV, hM, hE⟩ :=
        ihM _ _ _ ho
      refine ⟨([] ++ 0x7b :: ws) ++ (name ++ colon ++ val ++ more) ++ close, ?_,
        Value.object hopen (.some hN hC hV hM) hE⟩
      rw [hrest, hs]
      simp
  by_cases h2 : b = 0x5b
  · subst h2
    simp only [parseValue, beq_iff_eq, h1, ite_false, beq_self_eq_true, ite_true] at h
    obtain ⟨ws, hws, hrest⟩ := skipWs_split rest
    generalize hw : skipWs rest = w at h hrest
    rcases w with _ | ⟨c, rest'⟩
    · simp at h
    simp only at h
    have hopen : Structural 0x5b ([] ++ 0x5b :: ws) := structural_of ws_nil hws
    by_cases hc : c = 0x5d
    · subst hc
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨([] ++ 0x5b :: ws) ++ [] ++ ([] ++ [0x5d]), by simp [hrest], ?_⟩
      exact Value.array hopen Elements.none (structural_of ws_nil ws_nil)
    · simp only [hc, ite_false] at h
      obtain ⟨⟨vs, r'⟩, ho, he⟩ := map_eq_some h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨x, xs, first, more, close, rfl, hs, hV, hM, hE⟩ := ihE _ _ _ ho
      refine ⟨([] ++ 0x5b :: ws) ++ (first ++ more) ++ close, ?_,
        Value.array hopen (.some hV hM) hE⟩
      rw [hrest, hs]
      simp
  by_cases h3 : b = 0x22
  · subst h3
    simp only [parseValue, beq_iff_eq, h1, h2, ite_false, beq_self_eq_true, ite_true] at h
    obtain ⟨⟨content, r'⟩, ho, he⟩ := map_eq_some h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨body, hrest, hch⟩ := parseStringBody_spec ho
    exact ⟨0x22 :: (body ++ [0x22]), by simp [hrest], .string (.mk hch)⟩
  by_cases h4 : b = 0x74
  · subst h4
    simp only [parseValue, beq_iff_eq, h1, h2, h3, ite_false, beq_self_eq_true, ite_true] at h
    obtain ⟨r', ho, he⟩ := map_eq_some h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨[0x74, 0x72, 0x75, 0x65], by simp [dropPrefix_spec ho], .true⟩
  by_cases h5 : b = 0x66
  · subst h5
    simp only [parseValue, beq_iff_eq, h1, h2, h3, h4, ite_false, beq_self_eq_true,
      ite_true] at h
    obtain ⟨r', ho, he⟩ := map_eq_some h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨[0x66, 0x61, 0x6C, 0x73, 0x65], by simp [dropPrefix_spec ho], .false⟩
  by_cases h6 : b = 0x6e
  · subst h6
    simp only [parseValue, beq_iff_eq, h1, h2, h3, h4, h5, ite_false, beq_self_eq_true,
      ite_true] at h
    obtain ⟨r', ho, he⟩ := map_eq_some h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨[0x6E, 0x75, 0x6C, 0x6C], by simp [dropPrefix_spec ho], .null⟩
  simp only [parseValue, beq_iff_eq, h1, h2, h3, h4, h5, h6, ite_false] at h
  obtain ⟨⟨n, r'⟩, ho, he⟩ := map_eq_some h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨num, hs, hN⟩ := parseNumber_spec ho
  exact ⟨num, hs, .number hN⟩

theorem values_spec : ∀ f : Nat, ValuesSpec f := by
  intro f
  induction f with
  | zero => exact ⟨by simp [parseValue], by simp [parseElements], by simp [parseMembers]⟩
  | succ f ih =>
    exact ⟨fun _ _ _ h => value_step ih h, fun _ _ _ h => elements_step ih h,
      fun _ _ _ h => members_step ih h⟩

end SimdJson.Proofs.Rfc.Sound
