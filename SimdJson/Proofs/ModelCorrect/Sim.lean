import SimdJson.Proofs.ModelCorrect.Spec

/-!
# The simulation: the model follows the specification's recursion
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-- A token boundary at position `pos` (all bytes before it processed). -/
structure BPre (inp : Input) (s : S) (pos : Nat) : Prop where
  cur : inp.idx.toList.drop s.k = ix C0 (inp.bytes.toList.drop pos) pos
  ctrl : s.ctrl = false
  bs : s.bs = firstBackslash inp pos
  scope : s.scope ≤ s.tape.size
  tape : s.tape.size ≤ 2 * s.k + 1
  str : s.str.size ≤ 3 * pos
  kle : s.k ≤ inp.idx.size
  ple : pos ≤ inp.bytes.size

/-- A value starts at `p`; its first index entry has been consumed. -/
structure VPre (inp : Input) (s : S) (p : Nat) : Prop where
  cur : p :: inp.idx.toList.drop s.k = ix C0 (inp.bytes.toList.drop p) p
  ctrl : s.ctrl = false
  bs : s.bs = firstBackslash inp p
  scope : s.scope ≤ s.tape.size
  tape : s.tape.size + 1 ≤ 2 * s.k
  str : s.str.size ≤ 3 * p
  kle : s.k ≤ inp.idx.size

/-- After a value `d` that ends at `e`. -/
structure VPost (inp : Input) (s s' : S) (d : DomValue) (e : Nat) : Prop where
  tape : s'.tape.toList = s.tape.toList ++ encT d s.tape.size s.str.size
  str : s'.str.toList = s.str.toList ++ encS d
  scope : s'.scope = s.scope
  count : min s'.count Tape.maxCount = min s.count Tape.maxCount
  ok : DomOK d
  bnd : BPre inp s' e

/-- After the elements `ds` of an array and its `]`, which ends at `e`. -/
structure EPost (inp : Input) (s s' : S) (ds : List DomValue) (e : Nat) : Prop where
  tape : s'.tape.toList = s.tape.toList ++ encTE ds s.tape.size s.str.size
  str : s'.str.toList = s.str.toList ++ encSE ds
  scope : s'.scope = s.scope
  count : min s'.count Tape.maxCount = min (s.count + ds.length - 1) Tape.maxCount
  ok : DomOKE ds
  bnd : BPre inp s' e
  tclose : s'.tape.size ≤ 2 * s'.k

/-- After the members `ms` of an object and its `}`, which ends at `e`. -/
structure MPost (inp : Input) (s s' : S) (ms : List (List UInt8 × DomValue)) (e : Nat) : Prop where
  tape : s'.tape.toList = s.tape.toList ++ encTM ms s.tape.size s.str.size
  str : s'.str.toList = s.str.toList ++ encSM ms
  scope : s'.scope = s.scope
  count : min s'.count Tape.maxCount = min (s.count + ms.length - 1) Tape.maxCount
  ok : DomOKM ms
  bnd : BPre inp s' e
  tclose : s'.tape.size ≤ 2 * s'.k

/-- Scalars must be followed by a terminator. -/
def isScalarV : DomValue → Bool
  | .number _ => true
  | .bool _ => true
  | .null => true
  | _ => false

/-- The byte after a scalar is a terminator. -/
def TermOK (rest : List UInt8) : Prop := ∃ b r, rest = b :: r ∧ isTerminator b = true

/-- **Single value** in an array (`ctx = 1`) or object (`ctx = 2`). -/
def SVs (inp : Input) (f : Nat) : Prop :=
  ∀ (p : Nat) (s : S) (ctx : Nat), VPre inp s p → 2 * (inp.bytes.toList.drop p).length ≤ f →
    (ctx = 1 ∨ ctx = 2) →
    (pv f (inp.bytes.toList.drop p) = none → E inp (value inp s p ctx (contOf ctx)) = none) ∧
    (∀ d rest, pv f (inp.bytes.toList.drop p) = some (d, rest) →
      (isScalarV d = true → ¬ TermOK rest → E inp (value inp s p ctx (contOf ctx)) = none) ∧
      ((isScalarV d = true → TermOK rest) → ∃ s' e, inp.bytes.toList.drop e = rest ∧
        VPost inp s s' d e ∧ E inp (value inp s p ctx (contOf ctx)) = E inp (.next (contOf ctx) s')))

/-- **Array elements** from the element at `p` through `]`. -/
def ELs (inp : Input) (f : Nat) : Prop :=
  ∀ (p : Nat) (s : S), VPre inp s p → 2 * (inp.bytes.toList.drop p).length + 1 ≤ f → 1 ≤ s.count →
    (pe f (inp.bytes.toList.drop p) = none → E inp (.next (.arrValue p) s) = none) ∧
    (∀ ds rest, pe f (inp.bytes.toList.drop p) = some (ds, rest) → ∃ s' e,
      inp.bytes.toList.drop e = rest ∧ EPost inp s s' ds e ∧
      E inp (.next (.arrValue p) s) = E inp (.next .arrClose s'))

/-- **Object members** from the key at `p` through `}`. -/
def MLs (inp : Input) (f : Nat) : Prop :=
  ∀ (p : Nat) (s : S) (t : List UInt8), VPre inp s p → inp.bytes.toList.drop p = 0x22 :: t →
    2 * (inp.bytes.toList.drop p).length + 1 ≤ f → 1 ≤ s.count →
    (pm f (inp.bytes.toList.drop p) = none → E inp (key inp s p) = none) ∧
    (∀ ms rest, pm f (inp.bytes.toList.drop p) = some (ms, rest) → ∃ s' e,
      inp.bytes.toList.drop e = rest ∧ MPost inp s s' ms e ∧
      E inp (key inp s p) = E inp (.next .objClose s'))

/-! ## Glue -/

theorem bpre_next {inp : Input} {s : S} {pos : Nat} (h : BPre inp s pos) {c : UInt8} {r : List UInt8}
    (hs : skipWs (inp.bytes.toList.drop pos) = c :: r) :
    ∃ p', pos ≤ p' ∧ inp.bytes.toList.drop p' = c :: r ∧
      next inp s = some (p', c, { s with k := s.k + 1 }) ∧ isWhitespace c = false ∧
      VPre inp { s with k := s.k + 1 } p' := by
  obtain ⟨p', hle, hd, hn, hcur, hfb, hw⟩ := (boundary h.cur).2 c r hs
  refine ⟨p', hle, hd, hn, hw, ⟨by rw [hd]; exact hcur, h.ctrl, by rw [h.bs, hfb], h.scope,
    by have := h.tape; simp; omega, by have := h.str; simp; omega, ?_⟩⟩
  have := (next_some hn).1
  simp; omega

theorem ix_C0_struct {b : UInt8} (hb : isStructuralOp b = true) (t : List UInt8) (off : Nat) :
    ix C0 (b :: t) off = off :: ix C0 t (off + 1) := ix_struct hb false t off

theorem ix_C0_quote (t : List UInt8) (off : Nat) : ix C0 (0x22 :: t) off = off :: ix S1 t (off + 1) :=
  ix_quote false t off

theorem vpre_struct {inp : Input} {s : S} {p : Nat} {b : UInt8} {t : List UInt8} (hv : VPre inp s p)
    (hL : inp.bytes.toList.drop p = b :: t) (hb : isStructuralOp b = true) :
    inp.idx.toList.drop s.k = ix C0 t (p + 1) := by
  have := hv.cur; rw [hL, ix_C0_struct hb] at this; exact (List.cons.inj this).2

theorem vpre_quote {inp : Input} {s : S} {p : Nat} {t : List UInt8} (hv : VPre inp s p)
    (hL : inp.bytes.toList.drop p = 0x22 :: t) :
    inp.idx.toList.drop s.k = ix S1 t (p + 1) := by
  have := hv.cur; rw [hL, ix_C0_quote] at this; exact (List.cons.inj this).2

theorem fb_struct {inp : Input} {p : Nat} {b : UInt8} {t : List UInt8}
    (hL : inp.bytes.toList.drop p = b :: t) (hb : b ≠ 0x5c) :
    firstBackslash inp p = firstBackslash inp (p + 1) :=
  fb_skip inp [b] (r := t) hL (by simpa using hb)

theorem drop_len_le {L t : List UInt8} {p : Nat} {b : UInt8} (h : L.drop p = b :: t) :
    p + 1 ≤ L.length := by
  have := congrArg List.length h; simp at this; omega

/-- The state after `openScope` and the opening bracket is a token boundary. -/
theorem bpre_open {inp : Input} (hn : inp.idx.size < 2 ^ 31) {s : S} {p : Nat} {b : UInt8}
    {t : List UInt8} (ctx : Nat) (hv : VPre inp s p) (hL : inp.bytes.toList.drop p = b :: t)
    (hb : isStructuralOp b = true) : BPre inp (openScope s ctx) (p + 1) := by
  have hb' : b ≠ 0x5c := by intro e; subst e; simp [isStructuralOp] at hb
  have hlen := drop_len_le hL
  simp only [Array.length_toList] at hlen
  refine ⟨?_, hv.ctrl, ?_, ?_, ?_, ?_, hv.kle, hlen⟩
  · simp only [openScope]; rw [drop_succ_of_cons hL]; exact vpre_struct hv hL hb
  · simp only [openScope]; rw [hv.bs, fb_struct hL hb']
  · simp [openScope]
  · have := hv.tape; simp [openScope]; omega
  · have := hv.str; simp only [openScope]; omega

/-- The tape of `openScope`. -/
theorem openScope_tape' (s : S) (ctx : Nat) :
    (openScope s ctx).tape.toList =
      s.tape.toList ++ [linkWord s.count (s.tape.toList.length - s.scope) ctx] := by
  rw [openScope_tape]; simp

/-! ## Opening an array -/

theorem cv_arr {inp : Input} (hn : inp.idx.size < 2 ^ 31) {f : Nat} (hE : ELs inp f) :
    ∀ (p : Nat) (s : S) (t : List UInt8) (ctx : Nat), VPre inp s p →
      inp.bytes.toList.drop p = 0x5b :: t → 2 * t.length + 1 ≤ f → ctx ≤ 2 →
      (pv (f + 1) (0x5b :: t) = none → E inp (arrayOpen inp s ctx) = none) ∧
      (∀ d rest, pv (f + 1) (0x5b :: t) = some (d, rest) → ∃ s' e,
        inp.bytes.toList.drop e = rest ∧ VPost inp s s' d e ∧
        E inp (arrayOpen inp s ctx) = E inp (.next (contOf ctx) s')) := by
  intro p s t ctx hv hL hf hctx
  have hb0 := bpre_open hn ctx hv hL (by decide)
  have hLt : inp.bytes.toList.drop (p + 1) = t := drop_succ_of_cons hL
  have hT : s.tape.toList.length < 2 ^ 36 := by
    have := hv.tape; have := hv.kle; simp only [Array.length_toList]; omega
  rw [pv_arr]
  unfold arrayOpen
  cases hsk : skipWs t with
  | nil =>
    rw [(boundary hb0.cur).1 (by rw [hLt]; exact hsk)]
    exact ⟨fun _ => E_fail inp, fun d rest h => by cases h⟩
  | cons c r =>
    obtain ⟨p', hle, hd, hnx, hw, hvp⟩ := bpre_next hb0 (by rw [hLt]; exact hsk)
    rw [hnx]
    simp only
    have hlen : (c :: r).length ≤ t.length := by rw [← hsk]; exact JsonSpecFuel.skipWs_length_le t
    have hcl_gen : ∀ (s3 : S) (W : List UInt64), s3.tape.toList = (openScope s ctx).tape.toList ++ W →
        s3.scope = s.tape.size →
        ∃ s', closeScope s3 Tape.tagArrayOpen Tape.tagArrayClose = .next (contOf ctx) s' ∧
          s'.tape.toList = s.tape.toList ++ (Tape.openWord Tape.tagArrayOpen s3.count
            (s.tape.size + 1 + W.length) :: W ++ [Tape.word Tape.tagArrayClose s.tape.size]) ∧
          s'.count = min s.count Tape.maxCount ∧ s'.scope = s.scope ∧ s'.k = s3.k ∧
          s'.str = s3.str ∧ s'.ctrl = s3.ctrl ∧ s'.bs = s3.bs := by
      intro s3 W h3 hsc3
      rw [openScope_tape', List.append_assoc, List.singleton_append] at h3
      have := closeScope_eq (o := Tape.tagArrayOpen) (cl := Tape.tagArrayClose) h3
        (by rw [hsc3]; simp) hv.scope hT hctx
      simpa using this
    by_cases hc : c = 0x5d
    · subst hc
      simp only [beq_self_eq_true, ite_true]
      rw [E_next]
      simp only [step]
      obtain ⟨s', hcl, ht', hc', hsc', hk', hstr', hctrl', hbs'⟩ :=
        hcl_gen { (openScope s ctx) with k := (openScope s ctx).k + 1, count := 0 } [] (by simp)
          (by simp [openScope])
      rw [hcl]
      refine ⟨fun h => by simp at h, fun d rest h => ?_⟩
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hd' := drop_succ_of_cons hd
      refine ⟨s', p' + 1, hd', ⟨?_, ?_, hsc', ?_, trivial, ?_⟩, rfl⟩
      · rw [ht']; simp [encT, encTE, tlenE]
      · rw [hstr']; simp [openScope, encS, encSE]
      · rw [hc']; simp
      · have hcur := hvp.cur
        rw [hd, ix_C0_struct (by decide)] at hcur
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hk', hd']; exact (List.cons.inj hcur).2
        · rw [hctrl']; exact hv.ctrl
        · rw [hbs', hvp.bs, fb_struct hd (by decide)]
        · rw [hsc', ← Array.length_toList, ht']; have := hv.scope; simp; omega
        · rw [← Array.length_toList, ht', hk']; have := hv.tape; simp [openScope]; omega
        · rw [hstr']; have := hv.str; simp [openScope]; omega
        · rw [hk']; exact hvp.kle
        · have := drop_len_le hd; simpa using this
    · simp only [beq_iff_eq, hc, ite_false]
      have hvp1 : VPre inp { (openScope s ctx) with k := (openScope s ctx).k + 1, count := 1 } p' :=
        ⟨hvp.cur, hvp.ctrl, hvp.bs, hvp.scope, hvp.tape, hvp.str, hvp.kle⟩
      have hel := hE p' _ hvp1 (by rw [hd]; omega) (by simp)
      rw [hd] at hel
      refine ⟨fun h => ?_, fun d rest h => ?_⟩
      · cases hpe : pe f (c :: r) with
        | some x => rw [hpe] at h; cases h
        | none => exact hel.1 hpe
      · obtain ⟨⟨ds, rest'⟩, hpe, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨s3, e, hde, hep, hE3⟩ := hel.2 ds rest' hpe
        rw [hE3, E_next]
        simp only [step]
        obtain ⟨s', hcl, ht', hc', hsc', hk', hstr', hctrl', hbs'⟩ :=
          hcl_gen s3 (encTE ds (s.tape.size + 1) s.str.size)
            (by rw [hep.tape]; simp [openScope])
            (by rw [hep.scope]; simp [openScope])
        rw [hcl]
        have hb3 := hep.bnd
        refine ⟨s', e, hde, ⟨?_, ?_, hsc', ?_, hep.ok, ?_⟩, rfl⟩
        · rw [ht', encTE_length]
          simp only [encT]
          rw [openWord_eq (c' := ds.length) (by have := hep.count; simpa using this)]
          simp
        · rw [hstr', hep.str]; simp [openScope, encS]
        · rw [hc']; simp
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hb3.ple⟩
          · rw [hk']; exact hb3.cur
          · rw [hctrl']; exact hb3.ctrl
          · rw [hbs']; exact hb3.bs
          · rw [hsc', ← Array.length_toList, ht']; have := hv.scope; simp; omega
          · have h1 : s'.tape.size = s3.tape.size + 1 := by
              rw [← Array.length_toList, ← Array.length_toList, ht', hep.tape]; simp [openScope]; omega
            rw [h1, hk']; have := hep.tclose; omega
          · rw [hstr']; exact hb3.str
          · rw [hk']; exact hb3.kle

theorem pm_not_quote (f : Nat) {c : UInt8} (hc : c ≠ 0x22) (r : List UInt8) : pm f (c :: r) = none := by
  cases f with
  | zero => simp [pm, parseMembers]
  | succ f => rw [pm_succ]; simp [hc]

theorem cv_obj {inp : Input} (hn : inp.idx.size < 2 ^ 31) {f : Nat} (hM : MLs inp f) :
    ∀ (p : Nat) (s : S) (t : List UInt8) (ctx : Nat), VPre inp s p →
      inp.bytes.toList.drop p = 0x7b :: t → 2 * t.length + 1 ≤ f → ctx ≤ 2 →
      (pv (f + 1) (0x7b :: t) = none → E inp (objectOpen inp s ctx) = none) ∧
      (∀ d rest, pv (f + 1) (0x7b :: t) = some (d, rest) → ∃ s' e,
        inp.bytes.toList.drop e = rest ∧ VPost inp s s' d e ∧
        E inp (objectOpen inp s ctx) = E inp (.next (contOf ctx) s')) := by
  intro p s t ctx hv hL hf hctx
  have hb0 := bpre_open hn ctx hv hL (by decide)
  have hLt : inp.bytes.toList.drop (p + 1) = t := drop_succ_of_cons hL
  have hT : s.tape.toList.length < 2 ^ 36 := by
    have := hv.tape; have := hv.kle; simp only [Array.length_toList]; omega
  rw [pv_obj]
  unfold objectOpen
  cases hsk : skipWs t with
  | nil =>
    rw [(boundary hb0.cur).1 (by rw [hLt]; exact hsk)]
    exact ⟨fun _ => E_fail inp, fun d rest h => by cases h⟩
  | cons c r =>
    obtain ⟨p', hle, hd, hnx, hw, hvp⟩ := bpre_next hb0 (by rw [hLt]; exact hsk)
    rw [hnx]
    simp only
    have hlen : (c :: r).length ≤ t.length := by rw [← hsk]; exact JsonSpecFuel.skipWs_length_le t
    have hcl_gen : ∀ (s3 : S) (W : List UInt64), s3.tape.toList = (openScope s ctx).tape.toList ++ W →
        s3.scope = s.tape.size →
        ∃ s', closeScope s3 Tape.tagObjectOpen Tape.tagObjectClose = .next (contOf ctx) s' ∧
          s'.tape.toList = s.tape.toList ++ (Tape.openWord Tape.tagObjectOpen s3.count
            (s.tape.size + 1 + W.length) :: W ++ [Tape.word Tape.tagObjectClose s.tape.size]) ∧
          s'.count = min s.count Tape.maxCount ∧ s'.scope = s.scope ∧ s'.k = s3.k ∧
          s'.str = s3.str ∧ s'.ctrl = s3.ctrl ∧ s'.bs = s3.bs := by
      intro s3 W h3 hsc3
      rw [openScope_tape', List.append_assoc, List.singleton_append] at h3
      have := closeScope_eq (o := Tape.tagObjectOpen) (cl := Tape.tagObjectClose) h3
        (by rw [hsc3]; simp) hv.scope hT hctx
      simpa using this
    by_cases hc : c = 0x7d
    · subst hc
      simp (config := { decide := true }) only [beq_self_eq_true, ite_true, ite_false]
      rw [E_next]
      simp only [step]
      obtain ⟨s', hcl, ht', hc', hsc', hk', hstr', hctrl', hbs'⟩ :=
        hcl_gen { (openScope s ctx) with k := (openScope s ctx).k + 1, count := 0 } [] (by simp)
          (by simp [openScope])
      rw [hcl]
      refine ⟨fun h => by simp at h, fun d rest h => ?_⟩
      simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hd' := drop_succ_of_cons hd
      refine ⟨s', p' + 1, hd', ⟨?_, ?_, hsc', ?_, trivial, ?_⟩, rfl⟩
      · rw [ht']; simp [encT, encTM, tlenM]
      · rw [hstr']; simp [openScope, encS, encSM]
      · rw [hc']; simp
      · have hcur := hvp.cur
        rw [hd, ix_C0_struct (by decide)] at hcur
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hk', hd']; exact (List.cons.inj hcur).2
        · rw [hctrl']; exact hv.ctrl
        · rw [hbs', hvp.bs, fb_struct hd (by decide)]
        · rw [hsc', ← Array.length_toList, ht']; have := hv.scope; simp; omega
        · rw [← Array.length_toList, ht', hk']; have := hv.tape; simp [openScope]; omega
        · rw [hstr']; have := hv.str; simp [openScope]; omega
        · rw [hk']; exact hvp.kle
        · have := drop_len_le hd; simpa using this
    · by_cases hq : c = 0x22
      · subst hq
        simp only [beq_self_eq_true, ite_true]
        have hvp1 : VPre inp { (openScope s ctx) with k := (openScope s ctx).k + 1, count := 1 } p' :=
          ⟨hvp.cur, hvp.ctrl, hvp.bs, hvp.scope, hvp.tape, hvp.str, hvp.kle⟩
        have hml := hM p' _ r hvp1 hd (by rw [hd]; omega) (by simp)
        rw [hd] at hml
        simp only [show ((0x22 : UInt8) = 0x7d) = False by decide, ite_false]
        refine ⟨fun h => ?_, fun d rest h => ?_⟩
        · cases hpm : pm f (0x22 :: r) with
          | some x => rw [hpm] at h; cases h
          | none => exact hml.1 hpm
        · obtain ⟨⟨ms, rest'⟩, hpm, he⟩ := Option.map_eq_some_iff.1 h
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨s3, e, hde, hep, hE3⟩ := hml.2 ms rest' hpm
          rw [hE3, E_next]
          simp only [step]
          obtain ⟨s', hcl, ht', hc', hsc', hk', hstr', hctrl', hbs'⟩ :=
            hcl_gen s3 (encTM ms (s.tape.size + 1) s.str.size)
              (by rw [hep.tape]; simp [openScope])
              (by rw [hep.scope]; simp [openScope])
          rw [hcl]
          have hb3 := hep.bnd
          refine ⟨s', e, hde, ⟨?_, ?_, hsc', ?_, hep.ok, ?_⟩, rfl⟩
          · rw [ht', encTM_length]
            simp only [encT]
            rw [openWord_eq (c' := ms.length) (by have := hep.count; simpa using this)]
            simp
          · rw [hstr', hep.str]; simp [openScope, encS]
          · rw [hc']; simp
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hb3.ple⟩
            · rw [hk']; exact hb3.cur
            · rw [hctrl']; exact hb3.ctrl
            · rw [hbs']; exact hb3.bs
            · rw [hsc', ← Array.length_toList, ht']; have := hv.scope; simp; omega
            · have h1 : s'.tape.size = s3.tape.size + 1 := by
                rw [← Array.length_toList, ← Array.length_toList, ht', hep.tape]; simp [openScope]; omega
              rw [h1, hk']; have := hep.tclose; omega
            · rw [hstr']; exact hb3.str
            · rw [hk']; exact hb3.kle
      · have hq' : (c == 0x22) = false := by simpa using hq
        have hc' : (c == 0x7d) = false := by simpa using hc
        simp only [hq', hc', Bool.false_eq_true, ite_false, hc]
        rw [pm_not_quote f hq]
        exact ⟨fun _ => E_fail inp, fun d rest h => by simp at h⟩

end SimdJson.Proofs.ModelCorrect
