import SimdJson.Proofs.SlowString.Loop
import SimdJson.Model.Stage2StringBound

/-!
# The escape loop's lookups stay at or before the closing position

`loop_in`: the induction of `loop_correct`, for `slowSegIn` / `slowUIn`. From a cursor `i` whose
bytes up to `q` form a Stage 1 string content, every cursor at which the loop looks up a
backslash is at most `q`.
-/

namespace SimdJson.Proofs.SlowString

open SimdJson.Spec SimdJson.Format SimdJson.Format.Stage2Tables SimdJson.Model.Stage2
open SimdJson.Proofs.ModelCorrect

theorem slowSegIn_done (inp : Input) (rd : Nat → UInt8) (q f i b : Nat)
    (hi : i ≤ q) (hb : q ≤ b) : slowSegIn inp rd q (f + 1) i b = true := by
  have he : min b q = q := by omega
  simp only [slowSegIn, he]
  by_cases hiq : i < q
  · simp [hiq, hi]
  · have : i = q := by omega
    subst this; simp

theorem slowSegIn_esc (inp : Input) (rd : Nat → UInt8) (q f i b : Nat)
    (hi : i ≤ b) (hb : b < q) :
    slowSegIn inp rd q (f + 1) i b =
      if 1 < escapeMap (rd (b + 1)).toNat then
        slowSegIn inp rd q f (b + 2) (firstBackslash inp (b + 2))
      else if escapeMap (rd (b + 1)).toNat == 0 then true
      else slowUIn inp rd q f b := by
  have he : min b q = b := by omega
  simp only [slowSegIn, he]
  by_cases hib : i < b
  · simp [hib, Nat.not_le.2 hb, show i ≤ q by omega]
  · have : i = b := by omega
    subst this; simp [Nat.not_le.2 hb, show i ≤ q by omega]

theorem esc_one_u {y : UInt8} (h1 : ¬ 1 < escapeMap y.toNat) (h0 : ¬ escapeMap y.toNat = 0) :
    y = 0x75 := by
  by_cases hyu : y = 0x75
  · exact hyu
  · cases hse : simpleEscape y with
    | none => exact absurd (esc_none hyu hse) h0
    | some ch => exact absurd (esc_some hse).1 h1

theorem loop_in (inp : Input) (rd : Nat → UInt8) (q : Nat) (x : UInt8) (tail : List UInt8)
    (hrd : ∀ k, k ≤ q → rd k = byte inp k) :
    ∀ fuel i rest, inp.bytes.toList.drop i = rest ++ x :: tail → q = i + rest.length →
      strTok rest = true → (x = 0x22 ∨ ∀ y ∈ rest, y ≠ 0x5c) →
      slowSegIn inp rd q fuel i (firstBackslash inp i) = true ∧
      ((∃ r, rest = 0x5c :: 0x75 :: r) → x = 0x22 → slowUIn inp rd q fuel i = true) := by
  intro fuel
  induction fuel with
  | zero => intro i rest _ _ _ _; exact ⟨by simp [slowSegIn], fun _ _ => by simp [slowUIn]⟩
  | succ f ih =>
    intro i rest hL hq hs hx
    have hsize : q < inp.bytes.size := by
      have := congrArg List.length hL
      simp only [List.length_drop, Array.length_toList, List.length_append, List.length_cons] at this
      omega
    have hR := rd_at inp rd q x tail hrd hL hq
    -- continuing at a later cursor with a quote at `q`
    have cont : ∀ k restk, x = 0x22 → inp.bytes.toList.drop k = restk ++ x :: tail →
        q = k + restk.length → strTok restk = true →
        (if isBsU rd k = true then slowUIn inp rd q f k
          else slowSegIn inp rd q f k (firstBackslash inp k)) = true := by
      intro k restk hx0 hLk hqk hsk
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
          exact (ih k _ hLk hqk hsk (Or.inl hx0)).2 ⟨t', rfl⟩ hx0
      · rw [if_neg hu]
        exact (ih k _ hLk hqk hsk (Or.inl hx0)).1
    constructor
    · rcases split_bs rest with hnb | ⟨pre, post, rfl, hpre⟩
      · have hfb : firstBackslash inp i = firstBackslash inp q := by
          rw [hq]; exact fb_skip inp rest hL hnb
        have hge : q ≤ firstBackslash inp q := (fb_le inp _ q (Nat.le_refl _) (by omega)).1
        rw [hfb]
        exact slowSegIn_done inp rd q f i _ (by omega) hge
      · have hx' : x = 0x22 := by
          rcases hx with h | h
          · exact h
          · exact absurd rfl (h 0x5c (by simp))
        have hs2 := strTok_append_raw pre _ hpre hs
        obtain ⟨y, post', rfl, hs3⟩ := strTok_bs_cons hs2
        have hL' : inp.bytes.toList.drop i = pre ++ (0x5c :: y :: post' ++ x :: tail) := by
          rw [hL]; simp
        have hL2 := drop_shift inp hL'
        have hfb : firstBackslash inp i = i + pre.length := by
          rw [fb_skip inp pre hL' (fun c hc => hpre c hc)]
          exact fb_hit inp (r := y :: post' ++ x :: tail) (by rw [hL2]; simp)
        have hqlen : q = i + pre.length + post'.length + 2 := by
          rw [hq]; simp only [List.length_append, List.length_cons]; omega
        rw [hfb, slowSegIn_esc inp rd q f i (i + pre.length) (by omega) (by omega)]
        have hy : rd (i + pre.length + 1) = y := by
          rw [Nat.add_assoc, hR _ (by omega), List.append_assoc, getD_append_right _ _ _ _ (by omega)]
          simp
        rw [hy]
        by_cases h1 : 1 < escapeMap y.toNat
        · rw [if_pos h1]
          exact (ih (i + pre.length + 2) post'
            (by rw [show i + pre.length + 2 = (i + pre.length) + [(0x5c : UInt8), y].length by simp]
                exact drop_shift inp (pre := [0x5c, y]) (by rw [hL2]; simp))
            (by omega) hs3 (Or.inl hx')).1
        · rw [if_neg h1]
          by_cases h0 : escapeMap y.toNat = 0
          · simp [h0]
          · have h0' : (escapeMap y.toNat == 0) = false := by simpa using h0
            rw [h0']
            simp only [Bool.false_eq_true, if_false]
            have hyu := esc_one_u h1 h0
            subst hyu
            exact (ih (i + pre.length) (0x5c :: 0x75 :: post') (by rw [hL2]; try simp)
              (by rw [hq]; simp only [List.length_append, List.length_cons]; omega) hs2
              (Or.inl hx')).2 ⟨post', rfl⟩ hx'
    · intro ⟨r, hr⟩ hx'
      subst hr
      have hs' : strTok r = true := by rwa [strTok_bs] at hs
      have hlenq : q = i + r.length + 2 := by rw [hq]; simp; omega
      simp only [slowUIn]
      rcases r with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, ah⟩⟩⟩⟩
      · have e : rd (i + 2) = 0x22 := by rw [hR 2 (by simp)]; simp [hx']
        rw [e, hex4_none (Or.inl rfl)]
      · have e : rd (i + 3) = 0x22 := by rw [hR 3 (by simp)]; simp [hx']
        rw [e, hex4_none (Or.inr (Or.inl rfl))]
      · have e : rd (i + 4) = 0x22 := by rw [hR 4 (by simp)]; simp [hx']
        rw [e, hex4_none (Or.inr (Or.inr (Or.inl rfl)))]
      · have e : rd (i + 5) = 0x22 := by rw [hR 5 (by simp)]; simp [hx']
        rw [e, hex4_none (Or.inr (Or.inr (Or.inr rfl)))]
      have e2 : rd (i + 2) = h1 := by rw [hR 2 (by simp)]; simp
      have e3 : rd (i + 3) = h2 := by rw [hR 3 (by simp)]; simp
      have e4 : rd (i + 4) = h3 := by rw [hR 4 (by simp)]; simp
      have e5 : rd (i + 5) = h4 := by rw [hR 5 (by simp)]; simp
      rw [e2, e3, e4, e5]
      cases hh : hex4 h1 h2 h3 h4 with
      | none => rfl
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
        · have hc : ¬ ((decide (55296 ≤ unit) && decide (unit < 57344)) = true) := by
            simp; omega
          rw [if_neg hc]
          exact cont (i + 6) ah hx' hL6 hq6 hs4
        · have hc : (decide (55296 ≤ unit) && decide (unit < 57344)) = true := by simp; omega
          have hc2 : ¬ 56320 ≤ unit := by omega
          rw [if_pos hc, if_neg hc2]
          by_cases hb : isBsU rd (i + 6) = true
          · rw [if_neg (by simp [hb])]
            rcases ah with _ | ⟨b2, _ | ⟨u2, _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | ⟨l4, ap⟩⟩⟩⟩⟩⟩
            · have e : rd (i + 6) = 0x22 := by rw [hR 6 (by simp)]; simp [hx']
              simp [isBsU, e] at hb
            · have e : rd (i + 7) = 0x22 := by rw [hR 7 (by simp)]; simp [hx']
              simp [isBsU, e] at hb
            · have e : rd (i + 8) = 0x22 := by rw [hR 8 (by simp)]; simp [hx']
              rw [e, hex4_none (Or.inl rfl)]
            · have e : rd (i + 9) = 0x22 := by rw [hR 9 (by simp)]; simp [hx']
              rw [e, hex4_none (Or.inr (Or.inl rfl))]
            · have e : rd (i + 10) = 0x22 := by rw [hR 10 (by simp)]; simp [hx']
              rw [e, hex4_none (Or.inr (Or.inr (Or.inl rfl)))]
            · have e : rd (i + 11) = 0x22 := by rw [hR 11 (by simp)]; simp [hx']
              rw [e, hex4_none (Or.inr (Or.inr (Or.inr rfl)))]
            · have e6 : rd (i + 6) = b2 := by rw [hR 6 (by simp)]; simp
              have e7 : rd (i + 7) = u2 := by rw [hR 7 (by simp)]; simp
              have hb2 : b2 = 0x5c ∧ u2 = 0x75 := by
                simp only [isBsU, e6, e7, Bool.and_eq_true, beq_iff_eq] at hb; exact hb
              obtain ⟨rfl, rfl⟩ := hb2
              have e8 : rd (i + 8) = l1 := by rw [hR 8 (by simp)]; simp
              have e9 : rd (i + 9) = l2 := by rw [hR 9 (by simp)]; simp
              have e10 : rd (i + 10) = l3 := by rw [hR 10 (by simp)]; simp
              have e11 : rd (i + 11) = l4 := by rw [hR 11 (by simp)]; simp
              rw [e8, e9, e10, e11]
              have hs6 : strTok (l1 :: l2 :: l3 :: l4 :: ap) = true := by rwa [strTok_bs] at hs4
              cases hl : hex4 l1 l2 l3 l4 with
              | none => rfl
              | some low =>
                dsimp only
                have hs7 : strTok ap = true := by rwa [strTok_hex4 hl] at hs6
                by_cases hlo : (decide (56320 ≤ low) && decide (low < 57344)) = true
                · rw [if_pos hlo]
                  have hL12 : inp.bytes.toList.drop (i + 12) = ap ++ x :: tail := by
                    have := drop_shift inp
                      (pre := [0x5c, 0x75, h1, h2, h3, h4, 0x5c, 0x75, l1, l2, l3, l4])
                      (rest := ap ++ x :: tail) (by rw [hL]; simp)
                    simpa using this
                  have hq12 : q = i + 12 + ap.length := by simp at hq6; omega
                  exact cont (i + 12) ap hx' hL12 hq12 hs7
                · rw [if_neg hlo]
          · rw [if_pos (by simp [hb])]
        · have hc : (decide (55296 ≤ unit) && decide (unit < 57344)) = true := by simp; omega
          have hc2 : 56320 ≤ unit := by omega
          rw [if_pos hc, if_pos hc2]

end SimdJson.Proofs.SlowString
