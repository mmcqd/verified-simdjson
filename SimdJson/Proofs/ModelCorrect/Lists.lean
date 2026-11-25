import SimdJson.Proofs.ModelCorrect.Value

/-!
# The simulation of array elements and object members
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

theorem pv_len {f : Nat} {l rest : List UInt8} {d : DomValue} (h : pv f l = some (d, rest)) :
    rest.length < l.length := by
  unfold pv at h
  split at h
  · cases h
  · rename_i v r hp
    obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact JsonSpecFuel.parseValue_length hp

theorem pv_nil (f : Nat) : pv f [] = none := by
  cases f <;> simp [pv, parseValue]

theorem pe_nil (f : Nat) : pe f [] = none := by
  cases f with
  | zero => simp [pe, parseElements]
  | succ f => rw [pe_succ, pv_nil]

theorem pm_nil (f : Nat) : pm f [] = none := by
  cases f <;> simp [pm, parseMembers]

/-- After a structural character at `p'` the state is a boundary. -/
theorem bpre_struct {inp : Input} {s : S} {p' : Nat} {c : UInt8} {r : List UInt8}
    (hv : VPre inp s p') (hd : inp.bytes.toList.drop p' = c :: r) (hc : isStructuralOp c = true) :
    BPre inp s (p' + 1) := by
  have hc' : c ≠ 0x5c := by intro e; subst e; simp [isStructuralOp] at hc
  have hlen := drop_len_le hd
  simp only [Array.length_toList] at hlen
  refine ⟨?_, hv.ctrl, ?_, hv.scope, by have := hv.tape; omega, by have := hv.str; omega, hv.kle, hlen⟩
  · rw [drop_succ_of_cons hd]; exact vpre_struct hv hd hc
  · rw [hv.bs, fb_struct hd hc']

/-- A value not followed by a terminator: whatever follows is not `,` `]` `}`. -/
theorem noterm_skip {rest : List UInt8} (h : ¬ TermOK rest) :
    skipWs rest = [] ∨ ∃ c r, skipWs rest = c :: r ∧ c ≠ 0x5d ∧ c ≠ 0x2c ∧ c ≠ 0x7d := by
  cases rest with
  | nil => left; rfl
  | cons b r =>
    have hb : isTerminator b = false := by
      cases hh : isTerminator b with
      | false => rfl
      | true => exact absurd ⟨b, r, rfl, hh⟩ h
    have hw : isWhitespace b = false := by
      cases hh : isWhitespace b with
      | false => rfl
      | true =>
        rw [isWhitespace_iff] at hh
        have := (isTerminator_iff b).2 (by rcases hh with h | h | h | h <;> simp [h])
        rw [this] at hb; cases hb
    right
    refine ⟨b, r, by simp [skipWs, hw], ?_, ?_, ?_⟩ <;> (intro e; subst e; revert hb; decide)

/-- The string step, packaged as a `VPost`. -/
theorem string_step {inp : Input} (hN : inp.bytes.size < 2 ^ 31) {s : S} {p : Nat}
    {t out rest : List UInt8} (hv : VPre inp s p) (hL : inp.bytes.toList.drop p = 0x22 :: t)
    (hps : parseStringBody t = some (out, rest)) :
    ∃ s1 e, stringAt inp s p = some s1 ∧ inp.bytes.toList.drop e = rest ∧
      VPost inp s s1 (.string out) e := by
  have hcur := vpre_quote hv hL
  obtain ⟨c, rfl, hlen, hst, hcur', hde⟩ := str_ok hL hcur hv.bs hps
  have hk := (stringAt_some hst).1
  have hq : inp.bytes.toList.drop (p + 1 + c.length) = 0x22 :: rest :=
    drop_append_eq (drop_succ_of_cons hL)
  have hqN := drop_len_le hq
  simp only [Array.length_toList] at hqN
  refine ⟨_, p + c.length + 2, hst, hde, ⟨?_, ?_, rfl, rfl, ?_, ?_⟩⟩
  · simp [pushString, encT]
  · simp [pushString, encS, strEnt]
  · simp only [DomOK]; omega
  · refine ⟨by simp only [pushString]; rw [hde]; exact hcur', by simp [pushString, hv.ctrl], rfl,
      ?_, ?_, ?_, ?_, by omega⟩
    · have := hv.scope; simp [pushString]; omega
    · have := hv.tape; simp [pushString]; omega
    · have := hv.str; simp [pushString, le32]; omega
    · show s.k + 1 ≤ _; omega

theorem min_add_congr {a b m : Nat} (h : min a Tape.maxCount = min b Tape.maxCount) :
    min (a + m) Tape.maxCount = min (b + m) Tape.maxCount := by
  simp only [Tape.maxCount] at *; omega

/-- **Array elements**: one more element. -/
theorem el_succ {inp : Input} {f : Nat} (hS : SVs inp f) (hE : ELs inp f) : ELs inp (f + 1) := by
  intro p s hv hf hc1
  have hstep : E inp (.next (.arrValue p) s) = E inp (value inp s p 1 (contOf 1)) := by
    rw [E_next]; rfl
  have hsv := hS p s 1 hv (by omega) (Or.inl rfl)
  rw [pe_succ, hstep]
  cases hpv : pv f (inp.bytes.toList.drop p) with
  | none => exact ⟨fun _ => hsv.1 hpv, fun ds rest h => by simp at h⟩
  | some dr =>
    obtain ⟨d, s2⟩ := dr
    have hlen2 := pv_len hpv
    obtain ⟨hbad, hgood⟩ := hsv.2 d s2 hpv
    simp only
    by_cases hcond : isScalarV d = true → TermOK s2
    · obtain ⟨s', e, hde, hpost, hEq⟩ := hgood hcond
      rw [hEq, E_next]
      have hct : contOf 1 = .arrCont := rfl
      rw [hct]
      simp only [step]
      have hb := hpost.bnd
      subst hde
      have hszT : s'.tape.size = s.tape.size + tlen d := by
        rw [← Array.length_toList, hpost.tape]; simp [encT_length]
      have hszS : s'.str.size = s.str.size + (encS d).length := by
        rw [← Array.length_toList, hpost.str]; simp
      cases hsk : skipWs (inp.bytes.toList.drop e) with
      | nil =>
        rw [(boundary hb.cur).1 hsk]
        exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩
      | cons c r =>
        obtain ⟨p', hle, hd, hnx, hw, hvp⟩ := bpre_next hb hsk
        have hlenr : (c :: r).length ≤ (inp.bytes.toList.drop e).length := by
          rw [← hsk]; exact JsonSpecFuel.skipWs_length_le _
        rw [hnx]
        simp only
        by_cases hcm : c = 0x2c
        · subst hcm
          simp (config := { decide := true }) only [beq_self_eq_true, ite_true, ite_false]
          have hb1 := bpre_struct hvp hd (by decide)
          have hb1' : BPre inp { s' with k := s'.k + 1, count := s'.count + 1 } (p' + 1) :=
            ⟨hb1.cur, hb1.ctrl, hb1.bs, hb1.scope, hb1.tape, hb1.str, hb1.kle, hb1.ple⟩
          have hdr : inp.bytes.toList.drop (p' + 1) = r := drop_succ_of_cons hd
          cases hsk2 : skipWs r with
          | nil =>
            rw [(boundary hb1'.cur).1 (by rw [hdr]; exact hsk2), pe_nil]
            exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩
          | cons c2 r2 =>
            obtain ⟨p2, hle2, hd2, hnx2, hw2, hvp2⟩ := bpre_next hb1' (by rw [hdr]; exact hsk2)
            rw [hnx2]
            simp only
            have hlen3 : (c2 :: r2).length ≤ r.length := by
              rw [← hsk2]; exact JsonSpecFuel.skipWs_length_le _
            have hel := hE p2 _ hvp2 (by rw [hd2]; simp only [List.length_cons] at hlenr hlen3 ⊢; omega) (by simp)
            rw [hd2] at hel
            refine ⟨fun h => ?_, fun ds rest h => ?_⟩
            · cases hpe : pe f (c2 :: r2) with
              | some x => rw [hpe] at h; cases h
              | none => exact hel.1 hpe
            · obtain ⟨⟨ds', rest'⟩, hpe, he⟩ := Option.map_eq_some_iff.1 h
              simp only [Prod.mk.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              obtain ⟨s4, e4, hde4, hep, hE4⟩ := hel.2 ds' rest' hpe
              refine ⟨s4, e4, hde4, ⟨?_, ?_, ?_, ?_, ⟨hpost.ok, hep.ok⟩, hep.bnd, hep.tclose⟩, hE4⟩
              · rw [hep.tape]; simp only [hpost.tape, encTE, List.append_assoc, hszT, hszS]
              · rw [hep.str]; simp only [hpost.str, encSE, List.append_assoc]
              · rw [hep.scope]; exact hpost.scope
              · rw [hep.count]
                have := min_add_congr (m := ds'.length) hpost.count
                simp only [List.length_cons]
                simp only [Tape.maxCount] at this ⊢; omega
        · by_cases hcr : c = 0x5d
          · subst hcr
            simp (config := { decide := true }) only [beq_self_eq_true, ite_true, ite_false]
            have hb1 := bpre_struct hvp hd (by decide)
            refine ⟨fun h => by simp at h, fun ds rest h => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨{ s' with k := s'.k + 1 }, p' + 1, drop_succ_of_cons hd,
              ⟨?_, ?_, hpost.scope, ?_, ⟨hpost.ok, trivial⟩, hb1, ?_⟩, rfl⟩
            · simp [hpost.tape, encTE]
            · simp [hpost.str, encSE]
            · simpa using hpost.count
            · have := hb.tape; simp; omega
          · have h1 : (c == 0x2c) = false := by simpa using hcm
            have h2 : (c == 0x5d) = false := by simpa using hcr
            simp only [h1, h2, hcm, hcr, Bool.false_eq_true, ite_false]
            exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩
    · have hs : isScalarV d = true := by
        cases hsd : isScalarV d with
        | true => rfl
        | false => exact absurd (fun h => by rw [hsd] at h; cases h) hcond
      have hnt : ¬ TermOK s2 := fun h => hcond (fun _ => h)
      refine ⟨fun _ => hbad hs hnt, fun ds rest h => ?_⟩
      rcases noterm_skip hnt with hsk | ⟨c, r, hsk, h1, h2, h3⟩
      · rw [hsk] at h; simp at h
      · rw [hsk] at h; simp [h1, h2] at h

/-- `bpre_next` with the new state named. -/
theorem bpre_next' {inp : Input} {s : S} {pos : Nat} (h : BPre inp s pos) {c : UInt8} {r : List UInt8}
    (hs : skipWs (inp.bytes.toList.drop pos) = c :: r) :
    ∃ p' s', pos ≤ p' ∧ inp.bytes.toList.drop p' = c :: r ∧ next inp s = some (p', c, s') ∧
      VPre inp s' p' ∧ s'.tape = s.tape ∧ s'.str = s.str ∧ s'.scope = s.scope ∧
      s'.count = s.count ∧ s'.k = s.k + 1 := by
  obtain ⟨p', hle, hd, hnx, _, hvp⟩ := bpre_next h hs
  exact ⟨p', _, hle, hd, hnx, hvp, rfl, rfl, rfl, rfl, rfl⟩

theorem bpre_count {inp : Input} {s : S} {pos : Nat} (h : BPre inp s pos) (n : Nat) :
    BPre inp { s with count := n } pos :=
  ⟨h.cur, h.ctrl, h.bs, h.scope, h.tape, h.str, h.kle, h.ple⟩

theorem key_eq (inp : Input) (s : S) (p : Nat) : key inp s p =
    match stringAt inp s p with
    | none => .fail
    | some s =>
      match next inp s with
      | none => .fail
      | some (_, b, s) =>
        if b != 0x3a then .fail
        else
          match next inp s with
          | none => .fail
          | some (p, _, s) => .next (.objValue p) s := rfl

/-- **Object members**: one more member. -/
theorem ml_succ {inp : Input} (hN : inp.bytes.size < 2 ^ 31) {f : Nat} (hS : SVs inp f)
    (hM : MLs inp f) : MLs inp (f + 1) := by
  intro p s t hv hL hf hc1
  rw [hL, pm_succ]
  simp only [ne_eq, not_true_eq_false, ite_false]
  rw [hL] at hf
  simp only [List.length_cons] at hf
  rw [key_eq]
  cases hps : parseStringBody t with
  | none =>
    refine ⟨fun _ => ?_, fun _ _ h => by simp at h⟩
    rcases str_bad hL (vpre_quote hv hL) hv.bs hv.ctrl hps with h | ⟨s1, h, hc⟩
    · rw [h]; exact E_fail inp
    · rw [h]
      simp only
      cases h2 : next inp s1 with
      | none => exact E_fail inp
      | some x =>
        obtain ⟨_, b, s2⟩ := x
        have c2 := next_ctrl h2
        simp only
        split
        · exact E_fail inp
        · cases h3 : next inp s2 with
          | none => exact E_fail inp
          | some y =>
            obtain ⟨_, _, s3⟩ := y
            have c3 := next_ctrl h3
            exact E_ctrl inp (by rw [c3, c2, hc])
  | some ks =>
    obtain ⟨kstr, srest⟩ := ks
    have hlk := JsonSpecFuel.parseStringBody_length hps
    obtain ⟨s1, e1, hst, hde1, hpost1⟩ := string_step hN hv hL hps
    rw [hst]
    simp only
    have hb1 := hpost1.bnd
    subst hde1
    have hszT1 : s1.tape.size = s.tape.size + 1 := by
      rw [← Array.length_toList, hpost1.tape]; simp [encT]
    have hszS1 : s1.str.size = s.str.size + (strEnt kstr).length := by
      rw [← Array.length_toList, hpost1.str]; simp [encS]
    cases hsk : skipWs (inp.bytes.toList.drop e1) with
    | nil =>
      rw [(boundary hb1.cur).1 hsk]
      exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩
    | cons c r =>
      obtain ⟨p', s2, hle, hd, hnx, hvp, ht2, hs2, hsc2, hc2, hk2⟩ := bpre_next' hb1 hsk
      have hlenr : (c :: r).length ≤ (inp.bytes.toList.drop e1).length := by
        rw [← hsk]; exact JsonSpecFuel.skipWs_length_le _
      rw [hnx]
      simp only
      by_cases hcol : c = 0x3a
      · subst hcol
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false]
        have hbc := bpre_struct hvp hd (by decide)
        have hdr : inp.bytes.toList.drop (p' + 1) = r := drop_succ_of_cons hd
        cases hsk2 : skipWs r with
        | nil =>
          rw [(boundary hbc.cur).1 (by rw [hdr]; exact hsk2), pv_nil]
          exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩
        | cons c2 r2 =>
          obtain ⟨p2, s3, hle2, hd2, hnx2, hvp2, ht3, hs3, hsc3, hc3, hk3⟩ :=
            bpre_next' hbc (by rw [hdr]; exact hsk2)
          rw [hnx2]
          simp only
          have hlen3 : (c2 :: r2).length ≤ r.length := by
            rw [← hsk2]; exact JsonSpecFuel.skipWs_length_le _
          have hsv := hS p2 s3 2 hvp2
            (by rw [hd2]; simp only [List.length_cons] at hlenr hlen3 ⊢; omega) (Or.inr rfl)
          rw [hd2] at hsv
          rw [E_next, show step inp (.objValue p2) s3 = value inp s3 p2 2 (contOf 2) from rfl]
          cases hpv : pv f (c2 :: r2) with
          | none => exact ⟨fun _ => hsv.1 hpv, fun _ _ h => by simp at h⟩
          | some dr =>
            obtain ⟨d, s4⟩ := dr
            obtain ⟨hbad, hgood⟩ := hsv.2 d s4 hpv
            simp only
            by_cases hcond : isScalarV d = true → TermOK s4
            · obtain ⟨s5, e5, hde5, hpost5, hEq5⟩ := hgood hcond
              rw [hEq5, E_next, show contOf 2 = .objCont from rfl]
              simp only [step]
              have hb5 := hpost5.bnd
              subst hde5
              have hszT5 : s5.tape.size = s3.tape.size + tlen d := by
                rw [← Array.length_toList, hpost5.tape]; simp [encT_length]
              have hszS5 : s5.str.size = s3.str.size + (encS d).length := by
                rw [← Array.length_toList, hpost5.str]; simp
              cases hsk5 : skipWs (inp.bytes.toList.drop e5) with
              | nil =>
                rw [(boundary hb5.cur).1 hsk5]
                exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩
              | cons c6 r6 =>
                obtain ⟨p6, s6, hle6, hd6, hnx6, hvp6, ht6, hs6, hsc6, hc6, hk6⟩ := bpre_next' hb5 hsk5
                have hlen6 : (c6 :: r6).length ≤ (inp.bytes.toList.drop e5).length := by
                  rw [← hsk5]; exact JsonSpecFuel.skipWs_length_le _
                rw [hnx6]
                simp only
                by_cases hcm : c6 = 0x2c
                · subst hcm
                  simp (config := { decide := true }) only [beq_self_eq_true, ite_true, ite_false]
                  have hb6 := bpre_count (bpre_struct hvp6 hd6 (by decide)) (s6.count + 1)
                  have hdr6 : inp.bytes.toList.drop (p6 + 1) = r6 := drop_succ_of_cons hd6
                  cases hsk7 : skipWs r6 with
                  | nil =>
                    rw [(boundary hb6.cur).1 (by rw [hdr6]; exact hsk7), pm_nil]
                    exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩
                  | cons c7 r7 =>
                    obtain ⟨p7, s7, hle7, hd7, hnx7, hvp7, ht7, hs7, hsc7, hc7, hk7⟩ :=
                      bpre_next' hb6 (by rw [hdr6]; exact hsk7)
                    rw [hnx7]
                    simp only
                    have hlen7 : (c7 :: r7).length ≤ r6.length := by
                      rw [← hsk7]; exact JsonSpecFuel.skipWs_length_le _
                    have hlen4 := pv_len hpv
                    by_cases hq7 : c7 = 0x22
                    · subst hq7
                      simp only [beq_self_eq_true, ite_true]
                      have hml := hM p7 s7 r7 hvp7 hd7
                        (by rw [hd7]; simp only [List.length_cons] at hlenr hlen3 hlen6 hlen7 hlen4 ⊢
                            omega)
                        (by rw [hc7]; simp)
                      rw [hd7] at hml
                      refine ⟨fun h => ?_, fun ms rest h => ?_⟩
                      · cases hpm : pm f (0x22 :: r7) with
                        | some x => rw [hpm] at h; cases h
                        | none => exact hml.1 hpm
                      · obtain ⟨⟨ms', rest'⟩, hpm, he⟩ := Option.map_eq_some_iff.1 h
                        simp only [Prod.mk.injEq] at he
                        obtain ⟨rfl, rfl⟩ := he
                        obtain ⟨s8, e8, hde8, hmp, hE8⟩ := hml.2 ms' rest' hpm
                        have e7T : s7.tape = s5.tape := by rw [ht7]; exact ht6
                        have e7S : s7.str = s5.str := by rw [hs7]; exact hs6
                        have e3T : s3.tape = s1.tape := by rw [ht3, ht2]
                        have e3S : s3.str = s1.str := by rw [hs3, hs2]
                        refine ⟨s8, e8, hde8, ⟨?_, ?_, ?_, ?_, ?_, hmp.bnd, hmp.tclose⟩, hE8⟩
                        · rw [hmp.tape, e7T, e7S, hszT5, hszS5, hpost5.tape, e3T, e3S, hszT1, hszS1,
                            hpost1.tape]
                          simp only [encTM, encT, List.append_assoc, List.cons_append, List.nil_append,
                            Nat.add_assoc]
                        · rw [hmp.str, e7S, hpost5.str, e3S, hpost1.str]
                          simp only [encSM, encS, List.append_assoc]
                        · rw [hmp.scope, hsc7]; simp only; rw [hsc6, hpost5.scope, hsc3, hsc2, hpost1.scope]
                        · have a : min s5.count Tape.maxCount = min s.count Tape.maxCount := by
                            rw [hpost5.count, hc3, hc2, hpost1.count]
                          have b := min_add_congr (m := ms'.length) a
                          rw [hmp.count, hc7]
                          simp only [hc6, List.length_cons]
                          simp only [Tape.maxCount] at b ⊢; omega
                        · exact ⟨hpost1.ok, hpost5.ok, hmp.ok⟩
                    · have h1 : (c7 == 0x22) = false := by simpa using hq7
                      simp only [h1, Bool.false_eq_true, ite_false]
                      rw [pm_not_quote f hq7]
                      exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩
                · by_cases hcr : c6 = 0x7d
                  · subst hcr
                    simp (config := { decide := true }) only [beq_self_eq_true, ite_true, ite_false]
                    have hb7 := bpre_struct hvp6 hd6 (by decide)
                    refine ⟨fun h => by simp at h, fun ms rest h => ?_⟩
                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl⟩ := h
                    refine ⟨s6, p6 + 1, drop_succ_of_cons hd6, ⟨?_, ?_, ?_, ?_, ⟨hpost1.ok, hpost5.ok, trivial⟩,
                      hb7, ?_⟩, rfl⟩
                    · rw [ht6, hpost5.tape, ht3, ht2, hs3, hs2, hszT1, hszS1, hpost1.tape]
                      simp only [encTM, encT, List.append_assoc, List.cons_append, List.nil_append,
                        List.append_nil, Nat.add_assoc]
                    · rw [hs6, hpost5.str, hs3, hs2, hpost1.str]
                      simp only [encSM, encS, List.append_assoc, List.append_nil]
                    · rw [hsc6, hpost5.scope, hsc3, hsc2, hpost1.scope]
                    · rw [hc6, hpost5.count, hc3, hc2, hpost1.count]; simp
                    · rw [ht6, hk6]; have := hb5.tape; omega
                  · have h1 : (c6 == 0x2c) = false := by simpa using hcm
                    have h2 : (c6 == 0x7d) = false := by simpa using hcr
                    simp only [h1, h2, hcm, hcr, Bool.false_eq_true, ite_false]
                    exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩
            · have hs : isScalarV d = true := by
                cases hsd : isScalarV d with
                | true => rfl
                | false => exact absurd (fun h => by rw [hsd] at h; cases h) hcond
              have hnt : ¬ TermOK s4 := fun h => hcond (fun _ => h)
              refine ⟨fun _ => hbad hs hnt, fun ms rest h => ?_⟩
              rcases noterm_skip hnt with hsk | ⟨c, r, hsk, h1, h2, h3⟩
              · rw [hsk] at h; simp at h
              · rw [hsk] at h; simp [h2, h3] at h
      · have h1 : (c != 0x3a) = true := by simpa using hcol
        simp only [h1, ite_true, hcol, ite_false]
        exact ⟨fun _ => E_fail inp, fun _ _ h => by simp at h⟩

end SimdJson.Proofs.ModelCorrect
