import SimdJson.Proofs.ModelCorrect.Lists

/-!
# The whole document: the induction, the root value, and the end of the document
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-- **The simulation**, for every fuel. -/
theorem sim_all {inp : Input} (hn : inp.idx.size < 2 ^ 31) (hN : inp.bytes.size < 2 ^ 31) :
    ∀ f, SVs inp f ∧ ELs inp f ∧ MLs inp f := by
  intro f
  induction f with
  | zero =>
    refine ⟨fun p s ctx hv hf _ => ?_, fun p s hv hf _ => absurd hf (by omega),
      fun p s t hv hL hf _ => absurd hf (by omega)⟩
    have : inp.bytes.toList.drop p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have := hv.cur; rw [‹inp.bytes.toList.drop p = []›] at this; simp [ix] at this
  | succ f ih =>
    obtain ⟨hS, hE, hM⟩ := ih
    exact ⟨sv_succ hn hN hE hM, el_succ hS hE, ml_succ hN hS hM⟩

/-- The kernel's result at `.Ldocument_end`. -/
def finalOf (s : S) : Array UInt64 × Array UInt8 :=
  ((s.tape.push (Tape.word Tape.tagRoot 0)).setIfInBounds 0 (Tape.word Tape.tagRoot (s.tape.size + 1)),
    s.str)

theorem E_docEnd {inp : Input} {s : S} {e : Nat} (hb : BPre inp s e) :
    E inp (.next .docEnd s) =
      if skipWs (inp.bytes.toList.drop e) = [] then some (finalOf s) else none := by
  rw [E_next]
  simp only [step]
  by_cases hsk : skipWs (inp.bytes.toList.drop e) = []
  · have h1 : inp.idx.toList.drop s.k = [] := by rw [hb.cur]; exact (ix_nil_iff _ _).2 hsk
    have h2 : s.k = inp.idx.size := by
      have := List.drop_eq_nil_iff.1 h1; have := hb.kle; simp at *; omega
    simp only [h2, bne_self_eq_false, hb.ctrl, Bool.or_false, Bool.false_eq_true, ite_false, hsk,
      ite_true, E_done]
    rfl
  · have h1 : inp.idx.toList.drop s.k ≠ [] := by rw [hb.cur]; exact fun h => hsk ((ix_nil_iff _ _).1 h)
    have h2 : s.k ≠ inp.idx.size := by
      intro h; apply h1; rw [h]; simp
    have h3 : (s.k != inp.idx.size) = true := by simpa using h2
    simp only [h3, Bool.true_or, ite_true, hsk, ite_false, E_fail]

/-- A boundary after a scalar that is followed by the end of the input or a terminator. -/
theorem bpre_scalar' {inp : Input} {s s' : S} {p : Nat} {x rest : List UInt8} {tw : List UInt64}
    (hv : VPre inp s p) (hL : inp.bytes.toList.drop p = x ++ rest) (hx : x ≠ [])
    (hs : ∀ c ∈ x, scalarByte c = true) (ht : rest = [] ∨ TermOK rest) (htw : tw.length ≤ 2)
    (htape : s'.tape.toList = s.tape.toList ++ tw) (hk : s'.k = s.k) (hc : s'.ctrl = s.ctrl)
    (hbs : s'.bs = s.bs) (hsc : s'.scope = s.scope) (hstr : s'.str = s.str) :
    BPre inp s' (p + x.length) := by
  rcases ht with rfl | ht
  · have hcur := hv.cur
    rw [hL] at hcur
    have h1 := cur_scalar hx hs hcur
    have hd : inp.bytes.toList.drop (p + x.length) = [] := drop_append_eq hL
    have hsz : s'.tape.size = s.tape.size + tw.length := by
      rw [← Array.length_toList, htape]; simp
    have hlen := congrArg List.length hL
    simp only [List.length_drop, Array.length_toList, List.length_append, List.length_nil] at hlen
    have hx1 : 0 < x.length := List.length_pos_iff.mpr hx
    have hple : p + x.length ≤ inp.bytes.size := by omega
    refine ⟨?_, by rw [hc]; exact hv.ctrl, ?_, ?_, ?_, ?_, by rw [hk]; exact hv.kle, hple⟩
    · rw [hk, hd]; exact cur_term h1 (Or.inl rfl)
    · rw [hbs, hv.bs]
      exact fb_skip inp x hL (fun c hc' e => by have := hs c hc'; subst e; simp [scalarByte] at this)
    · rw [hsc, hsz]; have := hv.scope; omega
    · rw [hsz, hk]; have := hv.tape; omega
    · rw [hstr]; have := hv.str; omega
  · exact bpre_scalar hv hL hx hs ht htw htape hk hc hbs hsc hstr

theorem skipWs_nil_cases {r : List UInt8} (h : skipWs r = []) :
    r = [] ∨ ∃ b r', r = b :: r' ∧ isWhitespace b = true := by
  cases r with
  | nil => left; rfl
  | cons b r' =>
    right; refine ⟨b, r', rfl, ?_⟩
    cases hb : isWhitespace b with
    | true => rfl
    | false => simp [skipWs, hb] at h

/-- A root scalar: the model checks that no index follows and that the scalar is followed by
    the end of the input or a terminator; the specification that only whitespace follows. -/
theorem root_scalar {inp : Input} {s s'' : S} {p : Nat} {x r : List UInt8} {tw : List UInt64}
    {o : Outcome} (hv : VPre inp s p) (hL : inp.bytes.toList.drop p = x ++ r) (hx : x ≠ [])
    (hs : ∀ c ∈ x, scalarByte c = true) (htw : tw.length ≤ 2)
    (htape : s''.tape.toList = s.tape.toList ++ tw) (hk : s''.k = s.k) (hc : s''.ctrl = s.ctrl)
    (hbs : s''.bs = s.bs) (hsc : s''.scope = s.scope) (hstr : s''.str = s.str)
    (ho : o = if s.k != inp.idx.size then .fail
      else if rootTerminatedAt inp (p + x.length) then .next .docEnd s'' else .fail) :
    (skipWs r ≠ [] → E inp o = none) ∧
    (skipWs r = [] → BPre inp s'' (p + x.length) ∧ E inp o = E inp (.next .docEnd s'')) := by
  have hcur := hv.cur
  rw [hL] at hcur
  have hP := cur_scalar hx hs hcur
  have hd : inp.bytes.toList.drop (p + x.length) = r := drop_append_eq hL
  have hlen := congrArg List.length hL
  simp only [List.length_drop, Array.length_toList, List.length_append] at hlen
  have hx1 : 0 < x.length := List.length_pos_iff.mpr hx
  refine ⟨fun hne => ?_, fun hnil => ?_⟩
  · rw [ho]
    by_cases hkn : s.k = inp.idx.size
    · have hdn : inp.idx.toList.drop s.k = [] := by rw [hkn]; simp
      rw [hP] at hdn
      cases r with
      | nil => exact absurd rfl hne
      | cons b r' =>
        have hq : (p + x.length == inp.bytes.size) = false := by simp at hlen ⊢; omega
        have hterm : terminatedAt inp (p + x.length) = false := by
          cases ht : terminatedAt inp (p + x.length) with
          | false => rfl
          | true =>
            have hT := (terminatedAt_iff hd).1 ht
            obtain ⟨b', r'', he, hb'⟩ := hT
            cases he
            rw [ix_P1_term hb'] at hdn
            exact absurd ((ix_nil_iff _ _).1 hdn) hne
        simp [hkn, rootTerminatedAt, hq, hterm, E_fail]
    · have : (s.k != inp.idx.size) = true := by simpa using hkn
      simp [this, E_fail]
  · have ht : r = [] ∨ TermOK r := by
      rcases skipWs_nil_cases hnil with h | ⟨b, r', rfl, hw⟩
      · exact Or.inl h
      · exact Or.inr ⟨b, r', rfl, (isTerminator_iff b).2 (by
          rw [isWhitespace_iff] at hw; rcases hw with h | h | h | h <;> simp [h])⟩
    have hb := bpre_scalar' hv hL hx hs ht htw htape hk hc hbs hsc hstr
    refine ⟨hb, ?_⟩
    have hdn : inp.idx.toList.drop s.k = [] := by
      rw [cur_term hP ht]; exact (ix_nil_iff _ _).2 hnil
    have hkn : s.k = inp.idx.size := by
      have := List.drop_eq_nil_iff.1 hdn; have := hv.kle; simp at *; omega
    have hrt : rootTerminatedAt inp (p + x.length) = true := by
      rcases ht with rfl | hT
      · have : p + x.length = inp.bytes.size := by simp at hlen; omega
        simp [rootTerminatedAt, this]
      · simp [rootTerminatedAt, (terminatedAt_iff hd).2 hT]
    rw [ho]
    simp [hkn, hrt]

/-- What the model produces for a root value `d`. -/
def RootOK (inp : Input) (d : DomValue) (o : Outcome) : Prop :=
  ∃ s', s'.tape.toList = 0 :: encT d 1 0 ∧ s'.str.toList = encS d ∧ DomOK d ∧
    s'.tape.size ≤ 2 * inp.idx.size + 1 ∧ s'.str.size ≤ 3 * inp.bytes.size ∧
    E inp o = some (finalOf s')

/-- The relation between the root outcome and the specification's root value. -/
def RootRel (inp : Input) (F : Nat) (l : List UInt8) (o : Outcome) : Prop :=
  (pv F l = none → E inp o = none) ∧
  (∀ d rest, pv F l = some (d, rest) →
    (skipWs rest ≠ [] → E inp o = none) ∧ (skipWs rest = [] → RootOK inp d o))

theorem rootRel_of_post {inp : Input} {F : Nat} {l : List UInt8} {o : Outcome} {s1 : S}
    (ht1 : s1.tape.toList = [0]) (hs1 : s1.str.toList = [])
    (hnone : pv F l = none → E inp o = none)
    (hsome : ∀ d rest, pv F l = some (d, rest) → (skipWs rest ≠ [] → E inp o = none) ∧
      (skipWs rest = [] → ∃ s' e, inp.bytes.toList.drop e = rest ∧ VPost inp s1 s' d e ∧
        E inp o = E inp (.next .docEnd s'))) :
    RootRel inp F l o := by
  refine ⟨hnone, fun d rest h => ⟨(hsome d rest h).1, fun hnil => ?_⟩⟩
  obtain ⟨s', e, hde, hpost, hEq⟩ := (hsome d rest h).2 hnil
  have hb := hpost.bnd
  have h1 : s1.tape.size = 1 := by rw [← Array.length_toList, ht1]; rfl
  have h2 : s1.str.size = 0 := by rw [← Array.length_toList, hs1]; rfl
  refine ⟨s', ?_, ?_, hpost.ok, ?_, ?_, ?_⟩
  · rw [hpost.tape, ht1, h1, h2]; rfl
  · rw [hpost.str, hs1]; rfl
  · have := hb.tape; have := hb.kle; omega
  · have := hb.str; have := hb.ple; omega
  · rw [hEq, E_docEnd hb, hde, if_pos hnil]

theorem rootRel_of_value {inp : Input} {F : Nat} {l : List UInt8} {o : Outcome} {s1 : S}
    (ht1 : s1.tape.toList = [0]) (hs1 : s1.str.toList = [])
    (hnone : pv F l = none → E inp o = none)
    (hsome : ∀ d rest, pv F l = some (d, rest) → ∃ s' e, inp.bytes.toList.drop e = rest ∧
        VPost inp s1 s' d e ∧ E inp o = E inp (.next .docEnd s')) :
    RootRel inp F l o := by
  refine rootRel_of_post ht1 hs1 hnone (fun d rest h => ⟨fun hne => ?_, fun _ => hsome d rest h⟩)
  obtain ⟨s', e, hde, hpost, hEq⟩ := hsome d rest h
  rw [hEq, E_docEnd hpost.bnd, hde, if_neg hne]

theorem start_eq {inp : Input} {p : Nat} {b : UInt8} {s1 : S}
    (h : next inp (initial inp) = some (p, b, s1)) : start inp =
    if b == 0x5b then arrayOpen inp s1 0
    else if b == 0x7b then objectOpen inp s1 0
    else if b == 0x22 then
      match stringAt inp s1 p with
      | none => .fail
      | some s => .next .docEnd s
    else if s1.k != inp.idx.size then .fail
    else
      match literalOf (Stage2Tables.valueClass b.toNat) with
      | some (tag, lit) =>
        if spells inp p lit && rootTerminatedAt inp (p + lit.length) then
          .next .docEnd { s1 with tape := s1.tape.push (Tape.word tag 0) }
        else .fail
      | none =>
        match numberAt inp p with
        | none => .fail
        | some (d, q) => if rootTerminatedAt inp q then .next .docEnd (pushNumber s1 d) else .fail := by
  unfold start; rw [h]; rfl

theorem contOf_zero : contOf 0 = .docEnd := rfl

theorem root_lit {inp : Input} {s1 : S} {p f : Nat} {b : UInt8} {t lt : List UInt8} {tag : UInt8}
    {v : DomValue} {o : Outcome} (hv : VPre inp s1 p) (hL : inp.bytes.toList.drop p = b :: t)
    (ht1 : s1.tape.toList = [0]) (hs1 : s1.str.toList = [])
    (ho : o = if s1.k != inp.idx.size then .fail
      else if spells inp p (b :: lt) && rootTerminatedAt inp (p + (b :: lt).length) then
        .next .docEnd { s1 with tape := s1.tape.push (Tape.word tag 0) }
      else .fail)
    (hpv : pv (f + 1) (b :: t) = (dropPrefix lt t).map (fun r => (v, r)))
    (henc : ∀ ti si, encT v ti si = [Tape.word tag 0]) (hencS : encS v = []) (hok : DomOK v)
    (hbytes : ∀ c ∈ b :: lt, scalarByte c = true) :
    RootRel inp (f + 1) (b :: t) o := by
  cases hdp : dropPrefix lt t with
  | none =>
    have hsp : spells inp p (b :: lt) = false := by
      cases hs : spells inp p (b :: lt) with
      | false => rfl
      | true =>
        obtain ⟨r, hr⟩ := (spells_iff _ _ _ (by simp)).1 hs
        rw [hL] at hr
        simp only [List.cons_append, List.cons.injEq, true_and] at hr
        rw [(dropPrefix_iff lt t r).2 hr] at hdp; cases hdp
    have : E inp o = none := by
      rw [ho]; simp only [hsp, Bool.false_and, Bool.false_eq_true, ite_false]
      split <;> exact E_fail inp
    exact ⟨fun _ => this, fun _ _ h => by rw [hpv, hdp] at h; cases h⟩
  | some r =>
    have ht := (dropPrefix_iff lt t r).1 hdp
    have hL' : inp.bytes.toList.drop p = (b :: lt) ++ r := by rw [hL, ht]; rfl
    have hspl : spells inp p (b :: lt) = true := (spells_iff _ _ _ (by simp)).2 ⟨r, hL'⟩
    have ho' : o = if s1.k != inp.idx.size then .fail
        else if rootTerminatedAt inp (p + (b :: lt).length) then
          .next .docEnd { s1 with tape := s1.tape.push (Tape.word tag 0) } else .fail := by
      rw [ho]; simp only [hspl, Bool.true_and]
    have hrs := root_scalar (tw := [Tape.word tag 0])
      (s'' := { s1 with tape := s1.tape.push (Tape.word tag 0) }) hv hL' (by simp) hbytes (by simp) (by simp)
      rfl rfl rfl rfl rfl ho'
    refine rootRel_of_post ht1 hs1 (fun h => by rw [hpv, hdp] at h; simp at h) (fun d rest h => ?_)
    rw [hpv, hdp] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hrs.1, fun hnil => ?_⟩
    obtain ⟨hb, hE⟩ := hrs.2 hnil
    exact ⟨{ s1 with tape := s1.tape.push (Tape.word tag 0) }, p + (b :: lt).length, drop_append_eq hL',
      ⟨by simp [henc], by simp [hencS], rfl, rfl, hok, hb⟩, hE⟩

theorem root_num {inp : Input} {s1 : S} {p f : Nat} {b : UInt8} {t : List UInt8} {o : Outcome}
    (hv : VPre inp s1 p) (hL : inp.bytes.toList.drop p = b :: t)
    (ht1 : s1.tape.toList = [0]) (hs1 : s1.str.toList = [])
    (ho : o = if s1.k != inp.idx.size then .fail
      else match numberAt inp p with
        | none => .fail
        | some (d, q) => if rootTerminatedAt inp q then .next .docEnd (pushNumber s1 d) else .fail)
    (hpv : pv (f + 1) (b :: t) = match parseNumber (b :: t) with
      | none => none
      | some (n, r) => (toDomNumber n).map (fun d => (.number d, r))) :
    RootRel inp (f + 1) (b :: t) o := by
  have hp : p ≤ inp.bytes.size := by have := drop_len_le hL; simp at this; omega
  have hna0 := numberAt_eq inp hp
  rw [hL] at hna0
  have hfail : numberAt inp p = none → E inp o = none := by
    intro h; rw [ho, h]; split <;> exact E_fail inp
  cases hpn : parseNumber (b :: t) with
  | none =>
    rw [hpn] at hna0; simp only at hna0
    exact ⟨fun _ => hfail hna0, fun _ _ h => by rw [hpv, hpn] at h; cases h⟩
  | some nr =>
    obtain ⟨n, rest⟩ := nr
    rw [hpn] at hna0; simp only at hna0
    cases hdn : toDomNumber n with
    | none =>
      rw [hdn] at hna0; simp only [Option.map_none] at hna0
      exact ⟨fun _ => hfail hna0, fun _ _ h => by rw [hpv, hpn] at h; simp [hdn] at h⟩
    | some dn =>
      rw [hdn] at hna0; simp only [Option.map_some] at hna0
      obtain ⟨n', x, rest', hpn', hdn', hLx, hq, hx, hxne⟩ := numberAt_some inp hp hna0
      rw [hL, hpn] at hpn'
      simp only [Option.some.injEq, Prod.mk.injEq] at hpn'
      obtain ⟨rfl, rfl⟩ := hpn'
      have ho' : o = if s1.k != inp.idx.size then .fail
          else if rootTerminatedAt inp (p + x.length) then .next .docEnd (pushNumber s1 dn)
          else .fail := by
        rw [ho, hna0, hq]
      have hrs := root_scalar (tw := [(numberWords dn).1, (numberWords dn).2])
        (s'' := pushNumber s1 dn) hv hLx hxne
        (fun c hc => numChar_scalar (hx c hc)) (by simp) (by simp [pushNumber]) rfl rfl rfl rfl rfl ho'
      refine rootRel_of_post ht1 hs1
        (fun h => by rw [hpv, hpn] at h; simp only [hdn, Option.map_some] at h; cases h)
        (fun d r h => ?_)
      rw [hpv, hpn] at h
      simp only [hdn, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hrs.1, fun hnil => ?_⟩
      obtain ⟨hb, hE⟩ := hrs.2 hnil
      exact ⟨pushNumber s1 dn, p + x.length, drop_append_eq hLx,
        ⟨by simp [pushNumber, encT], by simp [encS, pushNumber], rfl, rfl, toDomNumber_ok hdn, hb⟩, hE⟩

theorem bpre_initial {inp : Input} (hidx : inp.idx.toList = ix C0 inp.bytes.toList 0) :
    BPre inp (initial inp) 0 := by
  refine ⟨by simp [initial, hidx], rfl, rfl, by simp [initial], by simp [initial], by simp [initial],
    by simp [initial], by omega⟩

/-- **The root**: the model's run and the specification's root value agree. -/
theorem root_main {inp : Input} (hn : inp.idx.size < 2 ^ 31) (hN : inp.bytes.size < 2 ^ 31)
    (hidx : inp.idx.toList = ix C0 inp.bytes.toList 0) :
    RootRel inp (parseFuel inp.bytes.size) (skipWs inp.bytes.toList) (start inp) := by
  have hb0 := bpre_initial hidx
  obtain ⟨_, hE, hM⟩ := sim_all hn hN (2 * inp.bytes.size + 1)
  have hF : parseFuel inp.bytes.size = (2 * inp.bytes.size + 1) + 1 := by simp [parseFuel]
  rw [hF]
  have hL0 : inp.bytes.toList.drop 0 = inp.bytes.toList := rfl
  have hlenL := JsonSpecFuel.skipWs_length_le inp.bytes.toList
  simp only [Array.length_toList] at hlenL
  cases hsk : skipWs inp.bytes.toList with
  | nil =>
    have : start inp = .fail := by
      unfold start; rw [(boundary hb0.cur).1 (by rw [hL0]; exact hsk)]
    rw [this]
    exact ⟨fun _ => E_fail inp, fun _ _ h => by rw [pv_nil] at h; cases h⟩
  | cons b t =>
    obtain ⟨p, s1, -, hd, hnx, hvp, ht2, hs2, -, -, -⟩ := bpre_next' hb0 (by rw [hL0]; exact hsk)
    rw [hsk] at hlenL
    simp only [List.length_cons] at hlenL
    have ht1 : s1.tape.toList = [0] := by rw [ht2]; rfl
    have hs1 : s1.str.toList = [] := by rw [hs2]; rfl
    rw [start_eq hnx]
    have hbyte := byte_of_drop inp hd
    by_cases h5b : b = 0x5b
    · subst h5b
      simp only [beq_self_eq_true, ite_true]
      have hcv := cv_arr hn hE p s1 t 0 hvp hd (by omega) (by omega)
      rw [contOf_zero] at hcv
      exact rootRel_of_value ht1 hs1 hcv.1 hcv.2
    have h5b' : (b == 0x5b) = false := by simpa using h5b
    by_cases h7b : b = 0x7b
    · subst h7b
      simp only [h5b', beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
      have hcv := cv_obj hn hM p s1 t 0 hvp hd (by omega) (by omega)
      rw [contOf_zero] at hcv
      exact rootRel_of_value ht1 hs1 hcv.1 hcv.2
    have h7b' : (b == 0x7b) = false := by simpa using h7b
    by_cases h22 : b = 0x22
    · subst h22
      simp only [h5b', h7b', beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]
      cases hps : parseStringBody t with
      | none =>
        refine ⟨fun _ => ?_, fun _ _ h => by rw [pv_str, hps] at h; simp at h⟩
        rcases str_bad hd (vpre_quote hvp hd) hvp.bs hvp.ctrl hps with h | ⟨s', h, hc⟩
        · rw [h]; exact E_fail inp
        · rw [h]; exact E_ctrl inp hc
      | some x =>
        obtain ⟨out, rest⟩ := x
        obtain ⟨s1', e, hst, hde, hpost⟩ := string_step hN hvp hd hps
        refine rootRel_of_value ht1 hs1 (fun h => by rw [pv_str, hps] at h; simp at h) (fun d r h => ?_)
        rw [pv_str, hps] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨s1', e, hde, hpost, by rw [hst]⟩
    have h22' : (b == 0x22) = false := by simpa using h22
    simp only [h5b', h7b', h22', Bool.false_eq_true, ite_false]
    by_cases h74 : b = 0x74
    · subst h74
      exact root_lit (lt := [0x72, 0x75, 0x65]) (tag := Tape.tagTrue) (v := .bool true) hvp hd ht1 hs1
        (by simp [Stage2Tables.valueClass, literalOf])
        (pv_lit _ _ t _ _ (Or.inl ⟨rfl, rfl, rfl⟩)) (fun _ _ => rfl) rfl trivial (by decide)
    by_cases h66 : b = 0x66
    · subst h66
      exact root_lit (lt := [0x61, 0x6c, 0x73, 0x65]) (tag := Tape.tagFalse) (v := .bool false) hvp hd
        ht1 hs1 (by simp [Stage2Tables.valueClass, literalOf])
        (pv_lit _ _ t _ _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) (fun _ _ => rfl) rfl trivial (by decide)
    by_cases h6e : b = 0x6e
    · subst h6e
      exact root_lit (lt := [0x75, 0x6c, 0x6c]) (tag := Tape.tagNull) (v := .null) hvp hd
        ht1 hs1 (by simp [Stage2Tables.valueClass, literalOf])
        (pv_lit _ _ t _ _ (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) (fun _ _ => rfl) rfl trivial (by decide)
    have hpv := pv_num (2 * inp.bytes.size + 1) b t ⟨h7b, h5b, h22, h74, h66, h6e⟩
    have hlit : literalOf (Stage2Tables.valueClass b.toNat) = none := by
      rw [valueClass_eq]
      simp only [h22, h74, h66, h6e, h5b, h7b, ite_false]
      split
      · simp [literalOf]
      · split <;> simp [literalOf]
    rw [hlit]
    by_cases hnum : isDigit b = true ∨ b = 0x2d
    · exact root_num hvp hd ht1 hs1 rfl hpv
    · have hd' : isDigit b = false := by simpa using (not_or.1 hnum).1
      have hm : b ≠ 0x2d := (not_or.1 hnum).2
      have hp : p ≤ inp.bytes.size := by have := drop_len_le hd; simp at this; omega
      have hna : numberAt inp p = none := by
        rw [numberAt_eq inp hp, hd, parseNumber_bad hd' hm]
      refine ⟨fun _ => ?_, fun _ _ h => by rw [hpv, parseNumber_bad hd' hm] at h; cases h⟩
      rw [hna]; split <;> exact E_fail inp

end SimdJson.Proofs.ModelCorrect
