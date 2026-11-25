import SimdJson.Proofs.ModelCorrect.Eval

/-!
# One token at a time: what `next`, `stringAt`, `numberAt`, `spells` do at a token boundary
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

variable {inp : Input}

/-! ## Reading an index -/

theorem idx_get {k q : Nat} {rest : List Nat} (h : inp.idx.toList.drop k = q :: rest) :
    ∃ hk : k < inp.idx.size, inp.idx[k] = q := by
  have hk : k < inp.idx.size := by
    have := congrArg List.length h; simp at this; omega
  refine ⟨hk, ?_⟩
  have := congrArg (·[0]?) h
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero, Array.getElem?_toList] at this
  rw [Array.getElem?_eq_getElem hk] at this
  exact Option.some.inj this

theorem drop_succ_idx {k q : Nat} {rest : List Nat} (h : inp.idx.toList.drop k = q :: rest) :
    inp.idx.toList.drop (k + 1) = rest := by
  rw [← List.drop_drop, h]; rfl

theorem next_of_drop {s : S} {q : Nat} {rest : List Nat} (h : inp.idx.toList.drop s.k = q :: rest) :
    next inp s = some (q, byte inp q, { s with k := s.k + 1 }) := by
  obtain ⟨hk, hq⟩ := idx_get h
  unfold next; rw [dif_pos hk]; simp [hq]

theorem next_of_nil {s : S} (h : inp.idx.toList.drop s.k = []) : next inp s = none := by
  unfold next
  have : ¬ s.k < inp.idx.size := by
    intro hk; have := congrArg List.length h; simp at this; omega
  rw [dif_neg this]

/-! ## Whitespace -/

theorem skipWs_split (l : List UInt8) :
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

theorem ws_ne_bs {x : UInt8} (h : isWhitespace x = true) : x ≠ 0x5c := by
  rintro rfl; simp [isWhitespace] at h

/-! ## `firstBackslash` and backslash-free stretches -/

theorem fb_in {i : Nat} : ∀ {c r : List UInt8}, inp.bytes.toList.drop i = c ++ r → 0x5c ∈ c →
    firstBackslash inp i < i + c.length
  | [], _, _, h => by simp at h
  | b :: c, r, h, hm => by
    have hi := drop_eq_cons_lt (t := c ++ r) h
    simp only [Array.length_toList] at hi
    by_cases hb : b = 0x5c
    · subst hb; rw [fb_hit inp (r := c ++ r) h]; simp
    · rw [fb_step inp hi, byte_of_drop inp (t := c ++ r) h]
      simp only [beq_iff_eq, hb, ite_false]
      have hm' : 0x5c ∈ c := by simp at hm; rcases hm with h' | h'; exact absurd h'.symm hb; exact h'
      have := fb_in (i := i + 1) (drop_succ_of_cons (t := c ++ r) h) hm'
      simp only [List.length_cons]; omega

theorem fb_noBs {i : Nat} {c r : List UInt8} (h : inp.bytes.toList.drop i = c ++ r)
    (hle : i + c.length ≤ firstBackslash inp i) : ∀ x ∈ c, x ≠ 0x5c := by
  intro x hx e; subst e
  have := fb_in h hx; omega

theorem fb_ge {i : Nat} (hi : i ≤ inp.bytes.size) : i ≤ firstBackslash inp i :=
  (fb_le inp _ i (Nat.le_refl _) hi).1

/-! ## The token after a boundary -/

/-- At a token boundary `pos` (Stage 1 state `C0`, `k` indices consumed), the next index is the
    first non-whitespace byte, if any. -/
theorem boundary {s : S} {pos : Nat} (hcur : inp.idx.toList.drop s.k = ix C0 (inp.bytes.toList.drop pos) pos) :
    (skipWs (inp.bytes.toList.drop pos) = [] → next inp s = none) ∧
    (∀ c r, skipWs (inp.bytes.toList.drop pos) = c :: r →
      ∃ p', pos ≤ p' ∧ inp.bytes.toList.drop p' = c :: r ∧
        next inp s = some (p', c, { s with k := s.k + 1 }) ∧
        p' :: inp.idx.toList.drop (s.k + 1) = ix C0 (c :: r) p' ∧
        firstBackslash inp pos = firstBackslash inp p' ∧
        isWhitespace c = false) := by
  obtain ⟨w, hw, hall⟩ := skipWs_split (inp.bytes.toList.drop pos)
  have hix := ix_skipWs (inp.bytes.toList.drop pos) pos
  have hlen : (inp.bytes.toList.drop pos).length - (skipWs (inp.bytes.toList.drop pos)).length =
      w.length := by
    conv => lhs; arg 1; rw [hw]
    simp
  rw [hlen] at hix
  refine ⟨fun h => next_of_nil (by rw [hcur, hix, h]; rfl), fun c r h => ?_⟩
  rw [h] at hw hix
  have hc := skipWs_head h
  have hd : inp.bytes.toList.drop (pos + w.length) = c :: r := drop_append_eq hw
  have hix2 := ix_C0_nonws hc r (pos + w.length)
  have hd2 : inp.idx.toList.drop s.k = (pos + w.length) :: ix (stage1StepGlobal C0 c).2 r (pos + w.length + 1) := by
    rw [hcur, hix, hix2]
  refine ⟨pos + w.length, by omega, hd, ?_, ?_, ?_, hc⟩
  · rw [next_of_drop hd2, byte_of_drop inp hd]
  · rw [drop_succ_idx hd2, hix2]
  · exact fb_skip inp w hw (fun x hx => ws_ne_bs (hall x hx))

/-! ## Strings -/

theorem utf8Encode_len (cp : Nat) :
    (utf8Encode cp).length ≤ 4 ∧ (cp < 0x10000 → (utf8Encode cp).length ≤ 3) := by
  unfold utf8Encode
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp; omega

theorem hexDigit_lt {b : UInt8} {v : Nat} (h : hexDigit b = some v) : v < 16 := by
  unfold hexDigit at h
  split at h
  · cases h; rename_i hb; simp at hb
    have := UInt8.le_iff_toNat_le.1 hb.2; simp at this; omega
  · split at h
    · cases h; rename_i _ hb; simp at hb
      have := UInt8.le_iff_toNat_le.1 hb.2; simp at this; omega
    · split at h
      · cases h; rename_i _ _ hb; simp at hb
        have := UInt8.le_iff_toNat_le.1 hb.2; simp at this; omega
      · cases h

theorem hex4_lt {a b c d : UInt8} {v : Nat} (h : hex4 a b c d = some v) : v < 0x10000 := by
  simp only [hex4] at h
  cases ha : hexDigit a <;> cases hb : hexDigit b <;> cases hc : hexDigit c <;>
    cases hd : hexDigit d <;> simp_all [Option.bind]
  have := hexDigit_lt ha; have := hexDigit_lt hb; have := hexDigit_lt hc; have := hexDigit_lt hd
  rw [← h]; omega

theorem unescape_len (c out : List UInt8) (cc : Bool) (h : unescape c = some (out, cc)) :
    out.length ≤ c.length := by
  fun_induction unescape c generalizing out cc with
  | case1 => simp at h; rw [← h.1]; simp
  | case2 b t _ ih =>
    obtain ⟨⟨o', c'⟩, hu, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.1]; have := ih _ _ hu; simp; omega
  | case5 _ _ _ _ _ _ _ ih =>
    obtain ⟨⟨o', c'⟩, hu, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.1]; have := ih _ _ hu; simp; omega
  | case7 _ _ _ _ _ _ _ _ _ low hx _ ih =>
    obtain ⟨⟨o', c'⟩, hu, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.1]; have := ih _ _ hu
    have := (utf8Encode_len low).2 (hex4_lt hx); simp; omega
  | case10 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨⟨o', c'⟩, hu, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; rw [← he.1]; have := ih _ _ hu
    simp only [List.length_append, List.length_cons]
    refine Nat.le_trans (Nat.add_le_add_right (utf8Encode_len _).1 _) ?_
    omega
  | _ => cases h

theorem fb_quote {p : Nat} {t : List UInt8} (hL : inp.bytes.toList.drop p = 0x22 :: t) :
    firstBackslash inp p = firstBackslash inp (p + 1) :=
  fb_skip inp [0x22] (r := t) hL (by simp)

/-- **A string the specification parses** is what `stringAt` copies or decodes. -/
theorem str_ok {s : S} {p : Nat} {t out rest : List UInt8}
    (hL : inp.bytes.toList.drop p = 0x22 :: t) (hcur : inp.idx.toList.drop s.k = ix S1 t (p + 1))
    (hbs : s.bs = firstBackslash inp p) (h : parseStringBody t = some (out, rest)) :
    ∃ c, t = c ++ 0x22 :: rest ∧ out.length ≤ c.length ∧
      stringAt inp s p =
        some (pushString { s with k := s.k + 1 } out false (firstBackslash inp (p + c.length + 2))) ∧
      inp.idx.toList.drop (s.k + 1) = ix C0 rest (p + c.length + 2) ∧
      inp.bytes.toList.drop (p + c.length + 2) = rest := by
  obtain ⟨c, rfl, htok, hu⟩ := psb_acc t out rest h
  have hfwd := ix_str_fwd c rest (p + 1) htok
  rw [← hcur] at hfwd
  obtain ⟨hk, hq⟩ := idx_get hfwd
  have hdrop := drop_succ_idx hfwd
  have ht : inp.bytes.toList.drop (p + 1) = c ++ 0x22 :: rest := drop_succ_of_cons hL
  have hq2 : inp.bytes.toList.drop (p + 1 + c.length) = 0x22 :: rest := drop_append_eq ht
  have he : inp.bytes.toList.drop (p + c.length + 2) = rest := by
    have := drop_succ_of_cons hq2; rw [← this]; congr 1; omega
  have hcont : (inp.bytes.extract (p + 1) (p + 1 + c.length)).toList = c := extract_of_drop inp ht
  have hfbq : firstBackslash inp (p + 1 + c.length) = firstBackslash inp (p + c.length + 2) := by
    rw [fb_quote hq2]; congr 1; omega
  have hN : p + c.length + 2 ≤ inp.bytes.size := by
    have := congrArg List.length he; have := congrArg List.length ht
    simp at *; omega
  refine ⟨c, rfl, unescape_len c out false hu, ?_, ?_, he⟩
  · unfold stringAt
    rw [dif_pos hk]
    simp only [hq]
    by_cases hbsc : 0x5c ∈ c
    · have h1 := fb_in ht hbsc
      have h2 := fb_ge (inp := inp) (i := p + 1) (by omega)
      rw [hbs, fb_quote hL]
      rw [if_pos (by omega), if_neg (by omega), hcont, hu]
      simp only
      rw [hfbq]
    · have hno : ∀ x ∈ c, x ≠ 0x5c := fun x hx e => hbsc (e ▸ hx)
      have h1 := fb_skip inp c ht hno
      have h2 := fb_ge (inp := inp) (i := p + 1 + c.length) (by omega)
      rw [hbs, fb_quote hL]
      rw [if_neg (by omega), hcont]
      have hr := unescape_raw c hno
      rw [hu] at hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, hany⟩ := hr
      rw [← hany, h1, hfbq]
  · rw [hdrop]; congr 1; omega

/-- **A string the specification rejects**: `stringAt` fails or records a control character. -/
theorem str_bad {s : S} {p : Nat} {t : List UInt8}
    (hL : inp.bytes.toList.drop p = 0x22 :: t) (hcur : inp.idx.toList.drop s.k = ix S1 t (p + 1))
    (hbs : s.bs = firstBackslash inp p) (hctrl : s.ctrl = false) (h : parseStringBody t = none) :
    stringAt inp s p = none ∨ ∃ s', stringAt inp s p = some s' ∧ s'.ctrl = true := by
  cases hix : ix S1 t (p + 1) with
  | nil =>
    left; unfold stringAt
    have : ¬ s.k < inp.idx.size := by
      intro hk; rw [hix] at hcur; have := congrArg List.length hcur; simp at this; omega
    rw [dif_neg this]
  | cons q rest' =>
    obtain ⟨c, r, rfl, htok, hq', -⟩ := ix_str_bwd t (p + 1) q rest' hix
    rw [hix] at hcur
    obtain ⟨hk, hq⟩ := idx_get hcur
    have ht : inp.bytes.toList.drop (p + 1) = c ++ 0x22 :: r := drop_succ_of_cons hL
    have hcont : (inp.bytes.extract (p + 1) (p + 1 + c.length)).toList = c := extract_of_drop inp ht
    have hspec : ∀ out, unescape c ≠ some (out, false) := by
      intro out hu; rw [psb_snd c out r htok hu] at h; cases h
    unfold stringAt
    rw [dif_pos hk]
    simp only [hq, hq']
    split
    · split
      · left; rfl
      · rw [hcont]
        cases hu : unescape c with
        | none => left; rfl
        | some oc =>
          obtain ⟨out, cc⟩ := oc
          cases cc with
          | false => exact absurd hu (hspec out)
          | true => right; exact ⟨_, rfl, by simp [pushString]⟩
    · rename_i hle
      have hle' : p + 1 + c.length ≤ firstBackslash inp (p + 1) := by
        rw [← fb_quote hL, ← hbs]; omega
      have hno := fb_noBs ht hle'
      have hr := unescape_raw c hno
      rw [hcont]
      right
      refine ⟨_, rfl, ?_⟩
      simp only [pushString, hctrl, Bool.false_or]
      cases hany : c.any (fun x => decide (x < 0x20)) with
      | true => rfl
      | false => rw [hany] at hr; exact absurd hr (hspec c)

/-! ## Scalars -/

theorem numChar_scalar {b : UInt8} (h : isNumberChar b = true) : scalarByte b = true := by
  simp only [isNumberChar, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((hd | rfl) | rfl) | rfl) | rfl) | rfl
  · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hd
    simp only [scalarByte, isWhitespace, isStructuralOp, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_iff_ne, ne_eq, ← UInt8.toNat_inj]
    simp at hd ⊢
    omega
  all_goals decide

theorem numChar_ne_bs {b : UInt8} (h : isNumberChar b = true) : b ≠ 0x5c := by
  have := numChar_scalar h
  intro e; subst e; simp [scalarByte] at this

/-- After a run of scalar bytes, Stage 1 is in state `P1`. -/
theorem cur_scalar {k p : Nat} {x rest : List UInt8} (hx : x ≠ []) (hs : ∀ c ∈ x, scalarByte c = true)
    (hcur : p :: inp.idx.toList.drop k = ix C0 (x ++ rest) p) :
    inp.idx.toList.drop k = ix P1 rest (p + x.length) := by
  obtain ⟨y, x', rfl⟩ := List.exists_cons_of_ne_nil hx
  rw [List.cons_append, ix_scalar_start (hs y (by simp)), ix_scalar_run x' rest
    (fun c hc => hs c (by simp [hc]))] at hcur
  rw [(List.cons.inj hcur).2]
  simp only [List.length_cons]; congr 1; omega

theorem cur_term {k e : Nat} {rest : List UInt8} (hcur : inp.idx.toList.drop k = ix P1 rest e)
    (ht : rest = [] ∨ ∃ b r, rest = b :: r ∧ isTerminator b = true) :
    inp.idx.toList.drop k = ix C0 rest e := by
  rcases ht with rfl | ⟨b, r, rfl, hb⟩
  · rw [hcur]; rfl
  · rw [hcur, ix_P1_term hb]

/-! ## Opening and closing a container -/

/-- The back-link word `openScope` writes. -/
def linkWord (c dist ctx : Nat) : UInt64 :=
  UInt64.ofNat (min c Tape.maxCount * 2 ^ 40 + dist * 8 + ctx)

/-- Where a closed container of context `ctx` continues. -/
def contOf (ctx : Nat) : Ctl := if ctx = 1 then .arrCont else if ctx = 2 then .objCont else .docEnd

theorem openScope_tape (s : S) (ctx : Nat) :
    (openScope s ctx).tape.toList = s.tape.toList ++ [linkWord s.count (s.tape.size - s.scope) ctx] := by
  simp [openScope, linkWord]

theorem closeScope_eq {s : S} {T0 W : List UInt64} {c0 sc0 ctx : Nat} {o cl : UInt8}
    (ht : s.tape.toList = T0 ++ linkWord c0 (T0.length - sc0) ctx :: W)
    (hsc : s.scope = T0.length) (hsc0 : sc0 ≤ T0.length) (hT : T0.length < 2 ^ 36) (hctx : ctx ≤ 2) :
    ∃ s', closeScope s o cl = .next (contOf ctx) s' ∧
      s'.tape.toList = T0 ++ (Tape.openWord o s.count (T0.length + 1 + W.length) :: W ++
        [Tape.word cl T0.length]) ∧
      s'.count = min c0 Tape.maxCount ∧ s'.scope = sc0 ∧ s'.k = s.k ∧ s'.str = s.str ∧
      s'.ctrl = s.ctrl ∧ s'.bs = s.bs := by
  have hsize : s.tape.size = T0.length + 1 + W.length := by
    rw [← Array.length_toList, ht]; simp; omega
  have hget : s.tape.getD s.scope 0 = linkWord c0 (T0.length - sc0) ctx := by
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ht, hsc]; simp
  have hmc : min c0 Tape.maxCount ≤ 0xffffff := Nat.min_le_right _ _
  have hv : min c0 Tape.maxCount * 2 ^ 40 + (T0.length - sc0) * 8 + ctx < 2 ^ 64 := by
    simp only [Tape.maxCount] at hmc ⊢; omega
  have hlink : (linkWord c0 (T0.length - sc0) ctx).toNat =
      min c0 Tape.maxCount * 2 ^ 40 + (T0.length - sc0) * 8 + ctx := by
    simp only [linkWord]; exact UInt64.toNat_ofNat_of_lt' hv
  have a1 : (min c0 Tape.maxCount * 2 ^ 40 + (T0.length - sc0) * 8 + ctx) % 2 = ctx % 2 := by omega
  have a2 : (min c0 Tape.maxCount * 2 ^ 40 + (T0.length - sc0) * 8 + ctx) / 2 % 2 = ctx / 2 % 2 := by
    omega
  have a3 : (min c0 Tape.maxCount * 2 ^ 40 + (T0.length - sc0) * 8 + ctx) / 2 ^ 40 =
      min c0 Tape.maxCount := by omega
  have a4 : (min c0 Tape.maxCount * 2 ^ 40 + (T0.length - sc0) * 8 + ctx) / 8 % 2 ^ 37 =
      T0.length - sc0 := by omega
  have hcl : closeScope s o cl = .next (contOf ctx)
      { s with
        tape := (s.tape.setIfInBounds s.scope (Tape.openWord o s.count s.tape.size)).push
          (Tape.word cl s.scope)
        count := min c0 Tape.maxCount
        scope := s.scope - (T0.length - sc0) } := by
    unfold closeScope
    simp only [hget, hlink, a1, a2, a3, a4]
    unfold contOf
    rcases (by omega : ctx = 0 ∨ ctx = 1 ∨ ctx = 2) with rfl | rfl | rfl <;> simp
  refine ⟨_, hcl, ?_, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · rw [Array.toList_push, Array.toList_setIfInBounds, ht, hsc, hsize]
    rw [List.set_append_right _ _ (by omega)]
    simp
  · simp only [hsc]; omega

end SimdJson.Proofs.ModelCorrect
