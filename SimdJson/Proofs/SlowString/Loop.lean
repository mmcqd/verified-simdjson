import SimdJson.Proofs.SlowString.Basic

/-!
# The escape loop decodes a Stage 1 string content

`loop_correct`: started at a cursor `i` from which the bytes up to the closing position `q` form
a Stage 1 string content (`strTok`), with the byte at `q` a quote (or no backslash before `q`),
`slowSeg` / `slowU` compute `unescape` of those bytes.
-/

namespace SimdJson.Proofs.SlowString

open SimdJson.Spec SimdJson.Format SimdJson.Format.Stage2Tables SimdJson.Model.Stage2
open SimdJson.Proofs.ModelCorrect

/-- The loop's result for an `unescape` result `r`, given what was decoded before. -/
def res (out : List UInt8) (c : Bool) (fb : Nat) (r : List UInt8 × Bool) :
    List UInt8 × Bool × Nat := (out ++ r.1, c || r.2, fb)

theorem res_comp (out pre : List UInt8) (c c' : Bool) (fb : Nat) :
    (res out c fb ∘ fun r : List UInt8 × Bool => (pre ++ r.1, c' || r.2)) = res (out ++ pre) (c || c') fb := by
  funext r; simp [res, Bool.or_assoc]

theorem res_comp' (out pre : List UInt8) (c : Bool) (fb : Nat) :
    (res out c fb ∘ fun r : List UInt8 × Bool => (pre ++ r.1, r.2)) = res (out ++ pre) c fb := by
  funext r; simp [res]

theorem getD_append_left {α : Type} (l l' : List α) (d : α) (k : Nat) (h : k < l.length) :
    (l ++ l').getD k d = l.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right {α : Type} (l l' : List α) (d : α) (k : Nat) (h : l.length ≤ k) :
    (l ++ l').getD k d = l'.getD (k - l.length) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

section
variable (inp : Input) (rd : Nat → UInt8) (q : Nat) (x : UInt8) (tail : List UInt8)

theorem rd_at (hrd : ∀ k, k ≤ q → rd k = byte inp k) {i : Nat} {rest : List UInt8}
    (hL : inp.bytes.toList.drop i = rest ++ x :: tail) (hq : q = i + rest.length)
    (k : Nat) (hk : k ≤ rest.length) : rd (i + k) = (rest ++ x :: tail).getD k 0 := by
  rw [hrd _ (by omega), byte_at inp hL k (by simp; omega)]

theorem drop_shift {i : Nat} {pre rest : List UInt8}
    (hL : inp.bytes.toList.drop i = pre ++ rest) :
    inp.bytes.toList.drop (i + pre.length) = rest := drop_append_eq hL

end

theorem loop_correct (inp : Input) (rd : Nat → UInt8) (q : Nat) (x : UInt8) (tail : List UInt8)
    (hrd : ∀ k, k ≤ q → rd k = byte inp k) :
    ∀ fuel i rest out c, inp.bytes.toList.drop i = rest ++ x :: tail → q = i + rest.length →
      strTok rest = true → (x = 0x22 ∨ ∀ y ∈ rest, y ≠ 0x5c) →
      (rest.length + 2 ≤ fuel → slowSeg inp rd q fuel i (firstBackslash inp i) out c =
          (unescape rest).map (res out c (firstBackslash inp q))) ∧
      (rest.length + 1 ≤ fuel → (∃ r, rest = 0x5c :: 0x75 :: r) → x = 0x22 →
          slowU inp rd q fuel i out c = (unescape rest).map (res out c (firstBackslash inp q))) := by
  intro fuel
  induction fuel with
  | zero => intro i rest out c _ _ _ _; exact ⟨fun h => by omega, fun h => by omega⟩
  | succ f ih =>
    intro i rest out c hL hq hs hx
    have hsize : q < inp.bytes.size := by
      have := congrArg List.length hL
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
      omega
    have hR := rd_at inp rd q x tail hrd hL hq
    -- continuing at a later cursor with a quote at `q`
    have cont : ∀ k restk o cc, x = 0x22 → inp.bytes.toList.drop k = restk ++ x :: tail →
        q = k + restk.length → strTok restk = true → restk.length + 2 ≤ f →
        (if isBsU rd k = true then slowU inp rd q f k o cc
          else slowSeg inp rd q f k (firstBackslash inp k) o cc) =
          (unescape restk).map (res o cc (firstBackslash inp q)) := by
      intro k restk o cc hx0 hLk hqk hsk hfk
      have hRk := rd_at inp rd q x tail hrd hLk hqk
      by_cases hu : isBsU rd k = true
      · rw [if_pos hu]
        simp only [isBsU, Bool.and_eq_true, beq_iff_eq] at hu
        obtain ⟨hu1, hu2⟩ := hu
        cases restk with
        | nil =>
          have := hRk 0 (by simp); simp [hu1, hx0] at this
        | cons a t =>
          have ha := hRk 0 (by simp)
          simp only [Nat.add_zero, hu1, List.cons_append, List.getD_cons_zero] at ha
          subst ha
          obtain ⟨y, t', rfl, -⟩ := strTok_bs_cons hsk
          have hy := hRk 1 (by simp)
          simp only [hu2, List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at hy
          subst hy
          exact (ih k _ o cc hLk hqk hsk (Or.inl hx0)).2 (by simp at hfk ⊢; omega) ⟨t', rfl⟩ hx0
      · rw [if_neg hu]
        exact (ih k _ o cc hLk hqk hsk (Or.inl hx0)).1 (by omega)
    constructor
    · intro hf
      rcases split_bs rest with hnb | ⟨pre, post, rfl, hpre⟩
      · -- no backslash before `q`: the segment is copied and the loop stops
        have hfb : firstBackslash inp i = firstBackslash inp q := by
          rw [hq]; exact fb_skip inp rest hL hnb
        have hge : q ≤ firstBackslash inp q := (fb_le inp _ q (Nat.le_refl _) (by omega)).1
        rw [hfb, slowSeg_done inp rd q f i _ out c (by omega) hge, unescape_raw rest hnb]
        have hseg : (List.range (q - i)).map (fun k => rd (i + k)) = rest := by
          rw [show q - i = rest.length by omega]
          apply range_map_eq
          intro k hk
          rw [hR k (by omega), getD_append_left _ _ _ _ hk]
        simp [hseg, res]
      · have hx' : x = 0x22 := by
          rcases hx with h | h
          · exact h
          · exact absurd rfl (h 0x5c (by simp))
        have hs2 := strTok_append_raw pre _ hpre hs
        obtain ⟨y, post', rfl, hs3⟩ := strTok_bs_cons hs2
        have hL' : inp.bytes.toList.drop i = pre ++ (0x5c :: y :: post' ++ x :: tail) := by
          rw [hL]; simp
        have hL2 := drop_shift inp hL'
        have hlen : (pre ++ 0x5c :: y :: post').length = pre.length + post'.length + 2 := by simp; omega
        have hfb : firstBackslash inp i = i + pre.length := by
          rw [fb_skip inp pre hL' (fun c hc => hpre c hc)]
          exact fb_hit inp (r := y :: post' ++ x :: tail) (by rw [hL2]; simp)
        rw [hfb, slowSeg_esc inp rd q f i (i + pre.length) out c (by omega) (by omega)]
        have hseg : (List.range (i + pre.length - i)).map (fun k => rd (i + k)) = pre := by
          rw [Nat.add_sub_cancel_left]
          apply range_map_eq
          intro k hk
          rw [hR k (by omega), List.append_assoc, getD_append_left _ _ _ _ hk]
        have hy : rd (i + pre.length + 1) = y := by
          rw [Nat.add_assoc, hR _ (by omega), List.append_assoc, getD_append_right _ _ _ _ (by omega)]
          simp
        rw [hseg, hy, unescape_append_raw pre _ hpre, Option.map_map, res_comp]
        by_cases hyu : y = 0x75
        · subst hyu
          rw [esc_u]
          simp only [Nat.lt_irrefl, if_false, show ((1 : Nat) == 0) = false from rfl,
            Bool.false_eq_true]
          exact (ih (i + pre.length) (0x5c :: 0x75 :: post') (out ++ pre) _ (by rw [hL2]; try simp)
            (by rw [hq]; simp only [List.length_append, List.length_cons]; omega) hs2 (Or.inl hx')).2 (by simp at hf ⊢; omega) ⟨post', rfl⟩ hx'
        · cases hse : simpleEscape y with
          | none =>
            rw [esc_none hyu hse]
            have : unescape (0x5c :: y :: post') = none := by
              rw [unescape.eq_def]; simp [hyu, hse]
            simp [this]
          | some ch =>
            obtain ⟨h1, h2⟩ := esc_some hse
            rw [if_pos h1, h2]
            have hu : unescape (0x5c :: y :: post') =
                (unescape post').map (fun r => ([ch] ++ r.1, r.2)) := by
              rw [unescape.eq_def]; simp [hyu, hse]
            rw [hu, Option.map_map, res_comp']
            exact (ih (i + pre.length + 2) post' _ _
              (by rw [show i + pre.length + 2 = (i + pre.length) + [(0x5c : UInt8), y].length by simp]
                  exact drop_shift inp (pre := [0x5c, y]) (by rw [hL2]; simp))
              (by rw [hq]; simp only [List.length_append, List.length_cons]; omega) hs3 (Or.inl hx')).1 (by simp at hf; omega)
    · intro hf ⟨r, hr⟩ hx'
      subst hr
      have hs' : strTok r = true := by rwa [strTok_bs] at hs
      have hlenq : q = i + r.length + 2 := by rw [hq]; simp; omega
      simp only [slowU]
      rcases r with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, ah⟩⟩⟩⟩
      · have e : rd (i + 2) = 0x22 := by rw [hR 2 (by simp)]; simp [hx']
        rw [e, hex4_none (Or.inl rfl)]; simp [unescape]
      · have e : rd (i + 3) = 0x22 := by rw [hR 3 (by simp)]; simp [hx']
        rw [e, hex4_none (Or.inr (Or.inl rfl))]; simp [unescape]
      · have e : rd (i + 4) = 0x22 := by rw [hR 4 (by simp)]; simp [hx']
        rw [e, hex4_none (Or.inr (Or.inr (Or.inl rfl)))]; simp [unescape]
      · have e : rd (i + 5) = 0x22 := by rw [hR 5 (by simp)]; simp [hx']
        rw [e, hex4_none (Or.inr (Or.inr (Or.inr rfl)))]; simp [unescape]
      have e2 : rd (i + 2) = h1 := by rw [hR 2 (by simp)]; simp
      have e3 : rd (i + 3) = h2 := by rw [hR 3 (by simp)]; simp
      have e4 : rd (i + 4) = h3 := by rw [hR 4 (by simp)]; simp
      have e5 : rd (i + 5) = h4 := by rw [hR 5 (by simp)]; simp
      rw [e2, e3, e4, e5]
      cases hh : hex4 h1 h2 h3 h4 with
      | none => simp [unescape, hh]
      | some unit =>
        dsimp only
        have hs4 : strTok ah = true := by rwa [strTok_hex4 hh] at hs'
        have hL6 : inp.bytes.toList.drop (i + 6) = ah ++ x :: tail := by
          have := drop_shift inp (pre := [0x5c, 0x75, h1, h2, h3, h4]) (rest := ah ++ x :: tail)
            (by rw [hL]; simp)
          simpa using this
        have hq6 : q = i + 6 + ah.length := by simp at hlenq; omega
        rcases (show (unit < 0xD800 ∨ 0xE000 ≤ unit) ∨ (0xD800 ≤ unit ∧ unit < 0xDC00) ∨
            (0xDC00 ≤ unit ∧ unit < 0xE000) by omega) with hu | hu | hu
        · -- a scalar value by itself
          have hc : ¬ ((decide (55296 ≤ unit) && decide (unit < 57344)) = true) := by
            simp; omega
          have hU : unescape (92 :: 117 :: h1 :: h2 :: h3 :: h4 :: ah) =
              (unescape ah).map (fun r => (utf8Encode unit ++ r.1, r.2)) := by
            have hu' : (decide (unit < 55296) || decide (57344 ≤ unit)) = true := by simp; omega
            rw [unescape.eq_def]; simp only [hh, hu', if_true]
            simp
          rw [if_neg hc, cont (i + 6) ah (out ++ utf8Encode unit) c hx' hL6 hq6 hs4
            (by simp at hf; omega), hU]
          cases unescape ah <;> simp [res]
        · -- a high surrogate: a low one must follow
          have hc : (decide (55296 ≤ unit) && decide (unit < 57344)) = true := by simp; omega
          have hc2 : ¬ 56320 ≤ unit := by omega
          have na : ¬ unit < 55296 := by omega
          have nb : ¬ 57344 ≤ unit := by omega
          rw [if_pos hc, if_neg hc2]
          rcases ah with _ | ⟨b2, _ | ⟨u2, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, ap⟩⟩⟩⟩⟩⟩
          · have e : rd (i + 6) = 0x22 := by rw [hR 6 (by simp)]; simp [hx']
            simp [isBsU, e, unescape, hh, na, nb, hc2]
          · have e : rd (i + 7) = 0x22 := by rw [hR 7 (by simp)]; simp [hx']
            simp [isBsU, e, unescape, hh, na, nb, hc2]
          · by_cases hb : isBsU rd (i + 6) = true
            · have e : rd (i + 8) = 0x22 := by rw [hR 8 (by simp)]; simp [hx']
              rw [if_neg (by simp [hb]), e, hex4_none (Or.inl rfl)]
              simp [unescape, hh, na, nb, hc2]
            · rw [if_pos (by simp [hb])]
              simp [unescape, hh, na, nb, hc2]
          · by_cases hb : isBsU rd (i + 6) = true
            · have e : rd (i + 9) = 0x22 := by rw [hR 9 (by simp)]; simp [hx']
              rw [if_neg (by simp [hb]), e, hex4_none (Or.inr (Or.inl rfl))]
              simp [unescape, hh, na, nb, hc2]
            · rw [if_pos (by simp [hb])]
              simp [unescape, hh, na, nb, hc2]
          · by_cases hb : isBsU rd (i + 6) = true
            · have e : rd (i + 10) = 0x22 := by rw [hR 10 (by simp)]; simp [hx']
              rw [if_neg (by simp [hb]), e, hex4_none (Or.inr (Or.inr (Or.inl rfl)))]
              simp [unescape, hh, na, nb, hc2]
            · rw [if_pos (by simp [hb])]
              simp [unescape, hh, na, nb, hc2]
          · by_cases hb : isBsU rd (i + 6) = true
            · have e : rd (i + 11) = 0x22 := by rw [hR 11 (by simp)]; simp [hx']
              rw [if_neg (by simp [hb]), e, hex4_none (Or.inr (Or.inr (Or.inr rfl)))]
              simp [unescape, hh, na, nb, hc2]
            · rw [if_pos (by simp [hb])]
              simp [unescape, hh, na, nb, hc2]
          · have e6 : rd (i + 6) = b2 := by rw [hR 6 (by simp)]; simp
            have e7 : rd (i + 7) = u2 := by rw [hR 7 (by simp)]; simp
            by_cases hbu : b2 = 0x5c ∧ u2 = 0x75
            · obtain ⟨rfl, rfl⟩ := hbu
              have hb : isBsU rd (i + 6) = true := by simp [isBsU, e6, e7]
              have e8 : rd (i + 8) = l1 := by rw [hR 8 (by simp)]; simp
              have e9 : rd (i + 9) = l2 := by rw [hR 9 (by simp)]; simp
              have e10 : rd (i + 10) = l3 := by rw [hR 10 (by simp)]; simp
              have e11 : rd (i + 11) = l4 := by rw [hR 11 (by simp)]; simp
              rw [if_neg (by simp [hb]), e8, e9, e10, e11]
              have hs6 : strTok (l1 :: l2 :: l3 :: l4 :: ap) = true := by rwa [strTok_bs] at hs4
              cases hl : hex4 l1 l2 l3 l4 with
              | none => simp [unescape, hh, hl, na, nb, hc2]
              | some low =>
                dsimp only
                have hs7 : strTok ap = true := by rwa [strTok_hex4 hl] at hs6
                by_cases hlo : 56320 ≤ low ∧ low < 57344
                · have hlo' : (decide (56320 ≤ low) && decide (low < 57344)) = true := by
                    simp; omega
                  rw [if_pos hlo']
                  have hL12 : inp.bytes.toList.drop (i + 12) = ap ++ x :: tail := by
                    have := drop_shift inp
                      (pre := [0x5c, 0x75, h1, h2, h3, h4, 0x5c, 0x75, l1, l2, l3, l4])
                      (rest := ap ++ x :: tail) (by rw [hL]; simp)
                    simpa using this
                  have hq12 : q = i + 12 + ap.length := by simp at hq6; omega
                  have hU : unescape (92 :: 117 :: h1 :: h2 :: h3 :: h4 :: 92 :: 117 :: l1 :: l2 ::
                      l3 :: l4 :: ap) = (unescape ap).map (fun r =>
                        (utf8Encode (65536 + (unit - 55296) * 1024 + (low - 56320)) ++ r.1, r.2)) := by
                    rw [unescape.eq_def]; simp [hh, hl, na, nb, hc2, hlo]
                  rw [cont (i + 12) ap _ c hx' hL12 hq12 hs7 (by simp at hf; omega), hU]
                  cases unescape ap <;> simp [res]
                · have hlo' : ¬ (decide (56320 ≤ low) && decide (low < 57344)) = true := by
                    intro h; apply hlo; simpa using h
                  rw [if_neg hlo']
                  simp [unescape, hh, hl, na, nb, hc2]
                  rw [if_neg hlo]; rfl
            · have hb : isBsU rd (i + 6) = false := by
                unfold isBsU; rw [e6, e7]
                by_cases a : b2 = 0x5c <;> by_cases b : u2 = 0x75 <;> simp_all
              rw [if_pos (by simp [hb])]
              simp [unescape, hh, na, nb, hc2]
              rw [if_neg hbu]; rfl
        · -- a lone low surrogate
          have hc : (decide (55296 ≤ unit) && decide (unit < 57344)) = true := by simp; omega
          have hc2 : 56320 ≤ unit := by omega
          have na : ¬ unit < 55296 := by omega
          have nb : ¬ 57344 ≤ unit := by omega
          rw [if_pos hc, if_pos hc2]
          simp [unescape, hh, na, nb, hc2]

end SimdJson.Proofs.SlowString
