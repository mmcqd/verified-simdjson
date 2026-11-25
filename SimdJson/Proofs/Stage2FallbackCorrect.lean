import SimdJson.Proofs.Fallback.Finish

/-!
# The exact fallback is exact

`bigRound` (long division) is the double nearest `n · 10^e`, and `exactFallback` (the kernel's
re-scan of a number's text with 768 kept digits and a sticky digit) is the double nearest the
number's value. The proofs are in `SimdJson/Proofs/Fallback/`:

* `RoundBase`, `Bits`: `binary64Bits` as a function of the rational value — it depends only on
  the value, two values with no rounding boundary between them round alike, and no boundary lies
  strictly inside an interval `(K · 10^m, (K + 1) · 10^m)` with `K` of 768 digits
  (`2^54 · 5^1075 < 10^768`); `bigRound` computes it;
* `Scan`, `Parse`: the fallback's scan reads the digits `parseNumber` reads, keeping the first
  768 significant ones and remembering whether a dropped one was non-zero;
* `Finish`: the sticky digit, the trailing-zero trim, the quick exits and the clamped exponent.
-/

namespace SimdJson.Proofs

open SimdJson.Spec SimdJson.Format SimdJson.Model.Stage2 SimdJson.Proofs.Fallback

theorem big_round_correct : BigRoundCorrectStatement := by
  intro n e hn
  rw [bigRound_eq_dec n e hn, nearestBits_dec n e hn]

theorem exact_fallback_correct : ExactFallbackCorrectStatement := by
  intro inp p n rest hp hsz h
  obtain ⟨hneg, f, cnt, ⟨digs, trunc, fe0⟩, e, hinv, hcnt, hfc, hexp, hok⟩ :=
    fbParse_spec inp p n rest hp h
  obtain ⟨g, r, hv, hr, ht, hfe, hl1, hl2, hz, hlo, hhi, hc⟩ := hinv
  simp only at hv ht hfe hl1 hl2 hz hlo hhi hc
  have p15 : (10 : Nat) ^ 15 = 1000000000000000 := by decide
  have p31 : (2 : Nat) ^ 31 = 2147483648 := by decide
  rw [p31] at hsz
  have hsign : signBit (byte inp p == 0x2d) = if n.negative then 2 ^ 63 else 0 := by
    rw [hneg]; rfl
  -- the exponent: read exactly, or clamped (then far outside the range of doubles)
  obtain ⟨fe, hfb, hfx⟩ : ∃ fe, fbParse inp p = (digs, trunc, fe) ∧
      (fe = fe0 + e ∨
        (∃ a : Nat, 1000000000000000 ≤ a ∧ fe = fe0 + a ∧ 1000000000000000 ≤ e) ∨
        (∃ a : Nat, 1000000000000000 ≤ a ∧ fe = fe0 - a ∧ e ≤ -1000000000000000)) := by
    rcases hok with ⟨hout, he0⟩ | ⟨sg, L, _, hout, he⟩
    · exact ⟨fe0, hout, Or.inl (by simp [he0])⟩
    · have hx := exp_fold L 0 0 (Or.inl rfl)
      rw [p15] at hx
      have hvL : L.foldl (fun acc d => acc * 10 + d) 0 = val L := rfl
      rw [hvL] at hx
      rcases hx with hx | ⟨hx1, hx2⟩
      · refine ⟨_, hout, Or.inl ?_⟩
        cases sg <;> simp only [he, hx, Bool.false_eq_true, if_false, if_true] <;> omega
      · cases sg
        · refine ⟨_, hout, Or.inr (Or.inl ⟨_, hx1, by simp, ?_⟩)⟩
          simp only [he, Bool.false_eq_true, if_false]; omega
        · refine ⟨_, hout, Or.inr (Or.inr ⟨_, hx1, by simp, ?_⟩)⟩
          simp only [he, if_true]; omega
  rw [exactFallback_eq hfb]
  by_cases hd : digs = []
  · -- no significant digit: signed zero on both sides
    subst hd
    have hw : n.mantissa = 0 := hz rfl
    unfold decimalToBinary64
    simp [hw, hsign]
  have hlen := length_pos hd
  have hV : 0 < val digs := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (hlo hd)
  have hg0 : 0 < 10 ^ g := Nat.pow_pos (by decide)
  have hw : 0 < n.mantissa := by
    have : 0 < val digs * 10 ^ g := Nat.mul_pos hV hg0
    omega
  have htr : trunc = true → digs.length = 768 := fun htt => by
    rw [htt] at ht
    have hr0 : r ≠ 0 := by simpa using ht.symm
    have hg : g ≠ 0 := fun h0 => by subst h0; simp at hr; exact hr0 hr
    exact Nat.le_antisymm hl1 (Nat.not_lt.1 fun h => hg (hl2 h))
  rw [if_neg (by simpa using hd), decimalToBinary64_pos _ _ _ hw, ← hsign]
  rcases hfx with hx | ⟨a, ha, hfea, he⟩ | ⟨a, ha, hfea, he⟩
  · exact final_exact _ digs trunc fe n.mantissa g r n.exponent hd hv hr ht
      (by rw [hx, hfe, hexp]; omega) hl1 hl2 (hlo hd) hhi
  · rw [final_huge _ digs trunc fe hd hV htr (by omega),
      dec_huge (j := 0) (by rw [Nat.pow_zero]; exact hw) (by omega)]
    rfl
  · have hwlt : n.mantissa < 10 ^ cnt := by
      have h1 : (val digs + 1) * 10 ^ g ≤ 10 ^ digs.length * 10 ^ g :=
        Nat.mul_le_mul_right _ hhi
      rw [Nat.succ_mul] at h1
      have h2 : 10 ^ digs.length * 10 ^ g ≤ 10 ^ cnt := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [final_tiny _ digs trunc fe hd hV htr (by omega), dec_tiny (j := cnt) hw hwlt (by omega)]
    simp

end SimdJson.Proofs
