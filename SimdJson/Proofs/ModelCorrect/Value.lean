import SimdJson.Proofs.ModelCorrect.Sim

/-!
# The simulation of one value
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-! ## The model's dispatch -/

section dispatch
variable {inp : Input} {s : S} {p ctx : Nat} {cont : Ctl}

theorem value_arr (h : byte inp p = 0x5b) : value inp s p ctx cont = arrayOpen inp s ctx := by
  unfold value; simp only []; rw [valueClass_eq, h]; simp [isDigit]

theorem value_obj (h : byte inp p = 0x7b) : value inp s p ctx cont = objectOpen inp s ctx := by
  unfold value; simp only []; rw [valueClass_eq, h]; simp [isDigit]

theorem value_str (h : byte inp p = 0x22) : value inp s p ctx cont =
    match stringAt inp s p with
    | none => .fail
    | some s => .next cont s := by
  unfold value; simp only []; rw [valueClass_eq, h]; simp [isDigit]
  cases stringAt inp s p <;> rfl

theorem value_lit {b : UInt8} {lt : List UInt8} {tag : UInt8} (h : byte inp p = b)
    (hb : (b = 0x74 ∧ lt = [0x72, 0x75, 0x65] ∧ tag = Tape.tagTrue) ∨
      (b = 0x66 ∧ lt = [0x61, 0x6c, 0x73, 0x65] ∧ tag = Tape.tagFalse) ∨
      (b = 0x6e ∧ lt = [0x75, 0x6c, 0x6c] ∧ tag = Tape.tagNull)) :
    value inp s p ctx cont =
      if spells inp p (b :: lt) && terminatedAt inp (p + (b :: lt).length) then
        .next cont { s with tape := s.tape.push (Tape.word tag 0) }
      else .fail := by
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (unfold value; simp only []; rw [valueClass_eq, h]; simp [isDigit, literalOf])

theorem value_num {b : UInt8} (h : byte inp p = b) (hb : isDigit b = true ∨ b = 0x2d) :
    value inp s p ctx cont =
      match numberAt inp p with
      | none => .fail
      | some (d, q) => if terminatedAt inp q then .next cont (pushNumber s d) else .fail := by
  rcases hb with hb | rfl
  · unfold value; simp only []; rw [valueClass_eq, h]; simp [hb]
    cases numberAt inp p with | none => rfl | some x => rfl
  · unfold value; simp only []; rw [valueClass_eq, h]; simp [isDigit]
    cases numberAt inp p with | none => rfl | some x => rfl

theorem value_bad {b : UInt8} (h : byte inp p = b) (hd : isDigit b = false)
    (hb : b ≠ 0x22 ∧ b ≠ 0x74 ∧ b ≠ 0x66 ∧ b ≠ 0x6e ∧ b ≠ 0x5b ∧ b ≠ 0x7b ∧ b ≠ 0x2d) :
    value inp s p ctx cont = .fail := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  unfold value; simp only []; rw [valueClass_eq, h]; simp [hd, h1, h2, h3, h4, h5, h6, h7, literalOf]

end dispatch

theorem terminatedAt_iff {inp : Input} {q : Nat} {rest : List UInt8}
    (h : inp.bytes.toList.drop q = rest) : terminatedAt inp q = true ↔ TermOK rest := by
  cases rest with
  | nil =>
    have : inp.bytes.size ≤ q := by
      have := congrArg List.length h; simp at this; omega
    simp [terminatedAt, TermOK]; omega
  | cons b r =>
    have hq := drop_len_le h
    simp only [Array.length_toList] at hq
    simp [terminatedAt, TermOK, byte_of_drop inp h]; intro; omega

theorem parseNumber_bad {b : UInt8} {t : List UInt8} (hd : isDigit b = false) (hm : b ≠ 0x2d) :
    parseNumber (b :: t) = none := by
  simp [parseNumber, hm, takeDigits, hd]

theorem dropPrefix_iff (lit t : List UInt8) (rest : List UInt8) :
    dropPrefix lit t = some rest ↔ t = lit ++ rest := by
  unfold dropPrefix
  constructor
  · intro h
    split at h
    · rename_i hp; cases h
      obtain ⟨r, hr⟩ := (List.isPrefixOf_iff_prefix.1 hp)
      rw [← hr, List.drop_left]
    · cases h
  · intro h; subst h
    rw [if_pos (List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)), List.drop_left]

/-! ## Scalars -/

/-- The boundary after a scalar that occupies `x`. -/
theorem bpre_scalar {inp : Input} {s s' : S} {p : Nat} {x rest : List UInt8} {tw : List UInt64}
    (hv : VPre inp s p) (hL : inp.bytes.toList.drop p = x ++ rest) (hx : x ≠ [])
    (hs : ∀ c ∈ x, scalarByte c = true) (ht : TermOK rest) (htw : tw.length ≤ 2)
    (htape : s'.tape.toList = s.tape.toList ++ tw) (hk : s'.k = s.k) (hc : s'.ctrl = s.ctrl)
    (hbs : s'.bs = s.bs) (hsc : s'.scope = s.scope) (hstr : s'.str = s.str) :
    BPre inp s' (p + x.length) := by
  have hcur := hv.cur
  rw [hL] at hcur
  have h1 := cur_scalar hx hs hcur
  have hd : inp.bytes.toList.drop (p + x.length) = rest := drop_append_eq hL
  have hsz : s'.tape.size = s.tape.size + tw.length := by
    rw [← Array.length_toList, htape]; simp
  have hlen := congrArg List.length hL
  simp only [List.length_drop, Array.length_toList, List.length_append] at hlen
  have hx1 : 0 < x.length := List.length_pos_iff.mpr hx
  refine ⟨?_, by rw [hc]; exact hv.ctrl, ?_, ?_, ?_, ?_, by rw [hk]; exact hv.kle, by omega⟩
  · rw [hk, hd]; exact cur_term h1 (Or.inr ht)
  · rw [hbs, hv.bs]
    exact fb_skip inp x hL (fun c hc' e => by have := hs c hc'; subst e; simp [scalarByte] at this)
  · rw [hsc, hsz]; have := hv.scope; omega
  · rw [hsz, hk]; have := hv.tape; omega
  · rw [hstr]; have := hv.str; omega

theorem sv_lit {inp : Input} {s : S} {p ctx f : Nat} {b : UInt8} {t lt : List UInt8} {tag : UInt8}
    {v : DomValue} (hv : VPre inp s p) (hL : inp.bytes.toList.drop p = b :: t)
    (hval : value inp s p ctx (contOf ctx) =
      if spells inp p (b :: lt) && terminatedAt inp (p + (b :: lt).length) then
        .next (contOf ctx) { s with tape := s.tape.push (Tape.word tag 0) }
      else .fail)
    (hpv : pv (f + 1) (b :: t) = (dropPrefix lt t).map (fun r => (v, r)))
    (henc : ∀ ti si, encT v ti si = [Tape.word tag 0]) (hencS : encS v = []) (hok : DomOK v)
    (hsc : isScalarV v = true) (hbytes : ∀ c ∈ b :: lt, scalarByte c = true) :
    (pv (f + 1) (b :: t) = none → E inp (value inp s p ctx (contOf ctx)) = none) ∧
    (∀ d rest, pv (f + 1) (b :: t) = some (d, rest) →
      (isScalarV d = true → ¬ TermOK rest → E inp (value inp s p ctx (contOf ctx)) = none) ∧
      ((isScalarV d = true → TermOK rest) → ∃ s' e, inp.bytes.toList.drop e = rest ∧
        VPost inp s s' d e ∧ E inp (value inp s p ctx (contOf ctx)) = E inp (.next (contOf ctx) s'))) := by
  rw [hpv, hval]
  refine ⟨fun h => ?_, fun d rest h => ?_⟩
  · have hdp : dropPrefix lt t = none := by cases hh : dropPrefix lt t <;> simp_all
    have : spells inp p (b :: lt) = false := by
      cases hs : spells inp p (b :: lt) with
      | false => rfl
      | true =>
        obtain ⟨r, hr⟩ := (spells_iff _ _ _ (by simp)).1 hs
        rw [hL] at hr
        simp only [List.cons_append, List.cons.injEq, true_and] at hr
        rw [(dropPrefix_iff lt t r).2 hr] at hdp; cases hdp
    simp [this, E_fail]
  · obtain ⟨r, hr, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have ht := (dropPrefix_iff lt t r).1 hr
    have hL' : inp.bytes.toList.drop p = (b :: lt) ++ r := by rw [hL, ht]; rfl
    have hspl : spells inp p (b :: lt) = true := (spells_iff _ _ _ (by simp)).2 ⟨r, hL'⟩
    have hd : inp.bytes.toList.drop (p + (b :: lt).length) = r := drop_append_eq hL'
    have hti := terminatedAt_iff hd
    refine ⟨fun _ hnt => ?_, fun hterm => ?_⟩
    · have : terminatedAt inp (p + (b :: lt).length) = false := by
        cases hh : terminatedAt inp (p + (b :: lt).length) with
        | false => rfl
        | true => exact absurd (hti.1 hh) hnt
      simp only [hspl, this, Bool.and_false, Bool.false_eq_true, ite_false, E_fail]
    · have hT := hterm hsc
      have htr : terminatedAt inp (p + (b :: lt).length) = true := hti.2 hT
      simp only [hspl, htr, Bool.and_self, ite_true]
      refine ⟨{ s with tape := s.tape.push (Tape.word tag 0) }, p + (b :: lt).length, hd,
        ⟨?_, ?_, rfl, rfl, hok, ?_⟩, rfl⟩
      · simp [henc]
      · simp [hencS]
      · exact bpre_scalar (tw := [Tape.word tag 0]) hv hL' (by simp) hbytes hT (by simp) (by simp) rfl rfl rfl rfl rfl

/-- The conclusion of `SVs` for one value. -/
def SVConcl (inp : Input) (f : Nat) (s : S) (p ctx : Nat) (l : List UInt8) : Prop :=
  (pv f l = none → E inp (value inp s p ctx (contOf ctx)) = none) ∧
  (∀ d rest, pv f l = some (d, rest) →
    (isScalarV d = true → ¬ TermOK rest → E inp (value inp s p ctx (contOf ctx)) = none) ∧
    ((isScalarV d = true → TermOK rest) → ∃ s' e, inp.bytes.toList.drop e = rest ∧
      VPost inp s s' d e ∧ E inp (value inp s p ctx (contOf ctx)) = E inp (.next (contOf ctx) s')))

theorem sv_num {inp : Input} {s : S} {p ctx f : Nat} {b : UInt8} {t : List UInt8}
    (hv : VPre inp s p) (hL : inp.bytes.toList.drop p = b :: t)
    (hval : value inp s p ctx (contOf ctx) =
      match numberAt inp p with
      | none => .fail
      | some (d, q) => if terminatedAt inp q then .next (contOf ctx) (pushNumber s d) else .fail)
    (hpv : pv (f + 1) (b :: t) = match parseNumber (b :: t) with
      | none => none
      | some (n, r) => (toDomNumber n).map (fun d => (.number d, r))) :
    SVConcl inp (f + 1) s p ctx (b :: t) := by
  have hp : p ≤ inp.bytes.size := by have := drop_len_le hL; simp at this; omega
  have hna0 := numberAt_eq inp hp
  rw [hL] at hna0
  unfold SVConcl
  rw [hpv, hval]
  cases hpn : parseNumber (b :: t) with
  | none =>
    rw [hpn] at hna0; simp only at hna0; rw [hna0]
    exact ⟨fun _ => E_fail inp, fun d rest h => by simp at h⟩
  | some nr =>
    obtain ⟨n, rest⟩ := nr
    rw [hpn] at hna0; simp only at hna0
    cases hdn : toDomNumber n with
    | none =>
      rw [hdn] at hna0; simp only [Option.map_none] at hna0; rw [hna0]
      exact ⟨fun _ => E_fail inp, fun d rest h => by simp [hdn] at h⟩
    | some dn =>
      rw [hdn] at hna0; simp only [Option.map_some] at hna0
      obtain ⟨n', x, rest', hpn', hdn', hLx, hq, hx, hxne⟩ := numberAt_some inp hp hna0
      rw [hL, hpn] at hpn'
      simp only [Option.some.injEq, Prod.mk.injEq] at hpn'
      obtain ⟨rfl, rfl⟩ := hpn'
      rw [hna0]
      simp only [hdn]
      have hd : inp.bytes.toList.drop (p + x.length) = rest := drop_append_eq hLx
      rw [← hq] at hd
      have hti := terminatedAt_iff hd
      refine ⟨fun h => by simp at h, fun d r h => ?_⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun _ hnt => ?_, fun hterm => ?_⟩
      · have : terminatedAt inp (inp.bytes.size - rest.length) = false := by
          cases hh : terminatedAt inp (inp.bytes.size - rest.length) with
          | false => rfl
          | true => exact absurd (hti.1 hh) hnt
        simp only [this, Bool.false_eq_true, ite_false, E_fail]
      · have hT := hterm rfl
        simp only [hti.2 hT, ite_true]
        refine ⟨pushNumber s dn, inp.bytes.size - rest.length, hd, ⟨?_, ?_, rfl, rfl, ?_, ?_⟩, rfl⟩
        · simp [pushNumber, encT]
        · simp [encS, pushNumber]
        · exact toDomNumber_ok hdn
        · rw [hq]
          exact bpre_scalar (tw := [(numberWords dn).1, (numberWords dn).2]) hv hLx hxne
            (fun c hc => numChar_scalar (hx c hc)) hT (by simp)
            (by simp [pushNumber]) rfl rfl rfl rfl rfl

theorem sv_str {inp : Input} (hN : inp.bytes.size < 2 ^ 31) {s : S} {p ctx f : Nat}
    {t : List UInt8} (hv : VPre inp s p) (hL : inp.bytes.toList.drop p = 0x22 :: t)
    (hval : value inp s p ctx (contOf ctx) =
      match stringAt inp s p with
      | none => .fail
      | some s => .next (contOf ctx) s) :
    SVConcl inp (f + 1) s p ctx (0x22 :: t) := by
  unfold SVConcl
  rw [pv_str, hval]
  have hcur := vpre_quote hv hL
  cases hps : parseStringBody t with
  | none =>
    refine ⟨fun _ => ?_, fun d rest h => by simp at h⟩
    rcases str_bad hL hcur hv.bs hv.ctrl hps with h | ⟨s', h, hc⟩
    · rw [h]; exact E_fail inp
    · rw [h]; exact E_ctrl inp hc
  | some x =>
    obtain ⟨out, rest⟩ := x
    obtain ⟨c, rfl, hlen, hst, hcur', hde⟩ := str_ok hL hcur hv.bs hps
    refine ⟨fun h => by simp at h, fun d rest' h => ?_⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun hs => by simp [isScalarV] at hs, fun _ => ?_⟩
    rw [hst]
    have hk := (stringAt_some hst).1
    have hq : inp.bytes.toList.drop (p + 1 + c.length) = 0x22 :: rest :=
      drop_append_eq (drop_succ_of_cons hL)
    have hqN := drop_len_le hq
    simp only [Array.length_toList] at hqN
    refine ⟨pushString { s with k := s.k + 1 } out false (firstBackslash inp (p + c.length + 2)),
      p + c.length + 2, hde, ⟨?_, ?_, rfl, rfl, ?_, ?_⟩, rfl⟩
    · simp [pushString, encT]
    · simp [pushString, encS, strEnt]
    · simp only [DomOK]; omega
    · refine ⟨by simp only [pushString]; rw [hde]; exact hcur', by simp [pushString, hv.ctrl], rfl,
        ?_, ?_, ?_, ?_, by omega⟩
      · have := hv.scope; simp [pushString]; omega
      · have := hv.tape; simp [pushString]; omega
      · have := hv.str; simp [pushString, le32]; omega
      · show s.k + 1 ≤ _; omega

theorem isScalar_arr {f : Nat} {t : List UInt8} {d : DomValue} {rest : List UInt8}
    (h : pv (f + 1) (0x5b :: t) = some (d, rest)) : isScalarV d = false := by
  rw [pv_arr] at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 h
      cases he; rfl

theorem isScalar_obj {f : Nat} {t : List UInt8} {d : DomValue} {rest : List UInt8}
    (h : pv (f + 1) (0x7b :: t) = some (d, rest)) : isScalarV d = false := by
  rw [pv_obj] at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 h
      cases he; rfl

theorem scalarByte_lit : ∀ c ∈ ([0x74, 0x72, 0x75, 0x65, 0x66, 0x61, 0x6c, 0x73, 0x6e] : List UInt8),
    scalarByte c = true := by decide

/-- **One value**, from the induction hypotheses on the container parsers. -/
theorem sv_succ {inp : Input} (hn : inp.idx.size < 2 ^ 31) (hN : inp.bytes.size < 2 ^ 31) {f : Nat}
    (hE : ELs inp f) (hM : MLs inp f) : SVs inp (f + 1) := by
  intro p s ctx hv hf hctx
  have hctx2 : ctx ≤ 2 := by omega
  have hctx' : ctx ≠ 0 := by omega
  cases hL : inp.bytes.toList.drop p with
  | nil => have := hv.cur; rw [hL] at this; simp [ix] at this
  | cons b t =>
    have hbyte := byte_of_drop inp hL
    rw [hL] at hf
    simp only [List.length_cons] at hf
    show SVConcl inp (f + 1) s p ctx (b :: t)
    by_cases h5b : b = 0x5b
    · subst h5b
      have := cv_arr hn hE p s t ctx hv hL (by omega) hctx2
      unfold SVConcl
      rw [value_arr hbyte]
      exact ⟨this.1, fun d rest h => ⟨fun hs => (by rw [isScalar_arr h] at hs; cases hs),
        fun _ => this.2 d rest h⟩⟩
    by_cases h7b : b = 0x7b
    · subst h7b
      have := cv_obj hn hM p s t ctx hv hL (by omega) hctx2
      unfold SVConcl
      rw [value_obj hbyte]
      exact ⟨this.1, fun d rest h => ⟨fun hs => (by rw [isScalar_obj h] at hs; cases hs),
        fun _ => this.2 d rest h⟩⟩
    by_cases h22 : b = 0x22
    · subst h22; exact sv_str hN hv hL (value_str hbyte)
    by_cases h74 : b = 0x74
    · subst h74
      exact sv_lit (lt := [0x72, 0x75, 0x65]) (tag := Tape.tagTrue) hv hL
        (value_lit hbyte (Or.inl ⟨rfl, rfl, rfl⟩)) (pv_lit f _ t _ _ (Or.inl ⟨rfl, rfl, rfl⟩))
        (fun _ _ => rfl) rfl trivial rfl (by decide)
    by_cases h66 : b = 0x66
    · subst h66
      exact sv_lit (lt := [0x61, 0x6c, 0x73, 0x65]) (tag := Tape.tagFalse) hv hL
        (value_lit hbyte (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        (pv_lit f _ t _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
        (fun _ _ => rfl) rfl trivial rfl (by decide)
    by_cases h6e : b = 0x6e
    · subst h6e
      exact sv_lit (lt := [0x75, 0x6c, 0x6c]) (tag := Tape.tagNull) hv hL
        (value_lit hbyte (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
        (pv_lit f _ t _ _ (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
        (fun _ _ => rfl) rfl trivial rfl (by decide)
    have hpv := pv_num f b t ⟨h7b, h5b, h22, h74, h66, h6e⟩
    by_cases hnum : isDigit b = true ∨ b = 0x2d
    · exact sv_num hv hL (value_num hbyte hnum) hpv
    · have hd : isDigit b = false := by simpa using (not_or.1 hnum).1
      have hm : b ≠ 0x2d := (not_or.1 hnum).2
      unfold SVConcl
      rw [hpv, parseNumber_bad hd hm, value_bad hbyte hd ⟨h22, h74, h66, h6e, h5b, h7b, hm⟩]
      exact ⟨fun _ => E_fail inp, fun d rest h => by simp at h⟩

end SimdJson.Proofs.ModelCorrect
