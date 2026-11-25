import SimdJson.Model.Stage2String
import SimdJson.Proofs.ModelCorrect.Bytes

namespace SimdJson.Proofs.SlowString

open SimdJson.Spec SimdJson.Format SimdJson.Format.Stage2Tables SimdJson.Model.Stage2
open SimdJson.Proofs.ModelCorrect

def escOK (x : UInt8) : Bool :=
  match simpleEscape x with
  | none => if x = 0x75 then escapeMap x.toNat == 1 else escapeMap x.toNat == 0
  | some ch => 1 < escapeMap x.toNat && UInt8.ofNat (escapeMap x.toNat) == ch

set_option maxRecDepth 100000 in
theorem escOK_all : ∀ n, n < 256 → escOK (UInt8.ofNat n) = true := by decide

theorem escOK_eq (x : UInt8) : escOK x = true := by
  have := escOK_all x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

theorem esc_u : escapeMap (0x75 : UInt8).toNat = 1 := by decide

theorem esc_none {x : UInt8} (hx : x ≠ 0x75) (h : simpleEscape x = none) : escapeMap x.toNat = 0 := by
  have := escOK_eq x
  simp only [escOK, h, hx, if_false] at this
  simpa using this

theorem esc_some {x ch : UInt8} (h : simpleEscape x = some ch) :
    1 < escapeMap x.toNat ∧ UInt8.ofNat (escapeMap x.toNat) = ch := by
  have := escOK_eq x
  simp only [escOK, h] at this
  simpa using this

theorem slowSeg_done (inp : Input) (rd : Nat → UInt8) (q f i b : Nat) (out : List UInt8) (c : Bool)
    (hi : i ≤ q) (hb : q ≤ b) :
    slowSeg inp rd q (f + 1) i b out c =
      some (out ++ (List.range (q - i)).map (fun k => rd (i + k)),
        c || ((List.range (q - i)).map (fun k => rd (i + k))).any (· < 0x20), b) := by
  have he : min b q = q := by omega
  simp only [slowSeg, he]
  by_cases hiq : i < q
  · simp [hiq]
  · have : i = q := by omega
    subst this; simp

theorem slowSeg_esc (inp : Input) (rd : Nat → UInt8) (q f i b : Nat) (out : List UInt8) (c : Bool)
    (hi : i ≤ b) (hb : b < q) :
    slowSeg inp rd q (f + 1) i b out c =
      if 1 < escapeMap (rd (b + 1)).toNat then
        slowSeg inp rd q f (b + 2) (firstBackslash inp (b + 2))
          (out ++ (List.range (b - i)).map (fun k => rd (i + k)) ++
            [UInt8.ofNat (escapeMap (rd (b + 1)).toNat)])
          (c || ((List.range (b - i)).map (fun k => rd (i + k))).any (· < 0x20))
      else if escapeMap (rd (b + 1)).toNat == 0 then none
      else slowU inp rd q f b (out ++ (List.range (b - i)).map (fun k => rd (i + k)))
          (c || ((List.range (b - i)).map (fun k => rd (i + k))).any (· < 0x20)) := by
  have he : min b q = b := by omega
  simp only [slowSeg, he]
  by_cases hib : i < b
  · simp [hib, Nat.not_le.2 hb]
  · have : i = b := by omega
    subst this; simp [Nat.not_le.2 hb]

theorem hexDigit_quote : hexDigit 0x22 = none := by decide

theorem hex4_none {a b c d : UInt8} (h : a = 0x22 ∨ b = 0x22 ∨ c = 0x22 ∨ d = 0x22) :
    hex4 a b c d = none := by
  have h' : hexDigit a = none ∨ hexDigit b = none ∨ hexDigit c = none ∨ hexDigit d = none := by
    rcases h with rfl | rfl | rfl | rfl <;> simp [hexDigit_quote]
  unfold hex4
  cases ha : hexDigit a <;> cases hb : hexDigit b <;> cases hc : hexDigit c <;>
    cases hd : hexDigit d <;> simp_all

theorem byte_at (inp : Input) {i : Nat} {W : List UInt8} (hL : inp.bytes.toList.drop i = W)
    (k : Nat) (hk : k < W.length) : byte inp (i + k) = W.getD k 0 := by
  have : inp.bytes.toList.drop (i + k) = W[k] :: W.drop (k + 1) := by
    rw [← List.drop_drop, hL, List.drop_eq_getElem_cons hk]
  rw [byte_of_drop inp this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

theorem range_map_eq (rd : Nat → UInt8) (i : Nat) (pre : List UInt8)
    (h : ∀ k, k < pre.length → rd (i + k) = pre.getD k 0) :
    (List.range pre.length).map (fun k => rd (i + k)) = pre := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [h k h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

theorem unescape_append_raw : ∀ (pre X : List UInt8), (∀ y ∈ pre, y ≠ 0x5c) →
    unescape (pre ++ X) = (unescape X).map (fun r => (pre ++ r.1, pre.any (· < 0x20) || r.2))
  | [], X, _ => by simp only [List.nil_append]; cases unescape X <;> simp
  | b :: pre, X, h => by
    have hb : b ≠ 0x5c := h b (by simp)
    have ih := unescape_append_raw pre X (fun y hy => h y (by simp [hy]))
    rw [List.cons_append, unescape.eq_def]
    simp only [bne_iff_ne, ne_eq, hb, not_false_eq_true, if_true, ih]
    cases unescape X with
    | none => rfl
    | some r =>
      simp only [Option.map_some, List.cons_append, List.any_cons, Option.some.injEq, Prod.mk.injEq,
        true_and]
      cases decide (b < 0x20) <;> cases r.2 <;> cases pre.any (fun x => decide (x < 0x20)) <;> rfl

theorem strTok_quote (l : List UInt8) : strTok (0x22 :: l) = false := by
  cases l <;> simp [strTok]

theorem strTok_append_raw : ∀ (pre t : List UInt8), (∀ y ∈ pre, y ≠ 0x5c) →
    strTok (pre ++ t) = true → strTok t = true
  | [], t, _, h => h
  | b :: pre, t, hp, h => by
    have hb : b ≠ 0x5c := hp b (by simp)
    have hq : b ≠ 0x22 := by
      rintro rfl; rw [List.cons_append, strTok_quote] at h; cases h
    rw [List.cons_append, strTok_cons_plain hq hb] at h
    exact strTok_append_raw pre t (fun y hy => hp y (by simp [hy])) h

theorem strTok_bs_cons {l : List UInt8} (h : strTok (0x5c :: l) = true) :
    ∃ y l', l = y :: l' ∧ strTok l' = true := by
  cases l with
  | nil => simp [strTok] at h
  | cons y l' => exact ⟨y, l', rfl, by rwa [strTok_bs] at h⟩

theorem split_bs : ∀ rest : List UInt8, (∀ y ∈ rest, y ≠ 0x5c) ∨
    ∃ pre post, rest = pre ++ 0x5c :: post ∧ ∀ y ∈ pre, y ≠ 0x5c
  | [] => Or.inl (by simp)
  | b :: t => by
    by_cases hb : b = 0x5c
    · exact Or.inr ⟨[], t, by simp [hb], by simp⟩
    · rcases split_bs t with h | ⟨pre, post, rfl, hp⟩
      · exact Or.inl (by simp [hb]; exact h)
      · exact Or.inr ⟨b :: pre, post, rfl, by simp [hb]; exact hp⟩

end SimdJson.Proofs.SlowString
