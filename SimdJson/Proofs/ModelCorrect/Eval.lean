import SimdJson.Proofs.ModelCorrect.Encode
import SimdJson.Proofs.Stage2ModelFacts

/-!
# The model's eventual result as a function

`E inp o` is what iterating `step` from `o` ends in. It is the unique `r` with `Result inp o r`
(`Stage2ModelFacts.iterate_result` gives existence), so it satisfies `E (.next c s) = E (step c s)`.
A run that has seen a control character (`ctrl`) ends in failure whatever follows.
-/

namespace SimdJson.Proofs.ModelCorrect

open SimdJson.Spec SimdJson.Model.Stage2 SimdJson.Format

/-- The eventual result of iterating `step` from `o`. -/
def E (inp : Input) (o : Outcome) : Option (Array UInt64 × Array UInt8) :=
  iterate inp (2 * inp.idx.size + 2) o

theorem E_result (inp : Input) (o : Outcome) : Result inp o (E inp o) :=
  iterate_result inp _ o (measure_le inp o)

theorem result_det {inp : Input} {o : Outcome} {r r' : Option (Array UInt64 × Array UInt8)}
    (h : Result inp o r) (h' : Result inp o r') : r = r' := by
  induction h generalizing r' with
  | fail => cases h'; rfl
  | done => cases h'; rfl
  | next _ ih => cases h'; rename_i h''; exact ih h''

theorem E_eq_of_result {inp : Input} {o : Outcome} {r : Option (Array UInt64 × Array UInt8)}
    (h : Result inp o r) : E inp o = r := result_det (E_result inp o) h

theorem E_next (inp : Input) (c : Ctl) (s : S) : E inp (.next c s) = E inp (step inp c s) :=
  E_eq_of_result (Result.next (E_result inp _))

theorem E_fail (inp : Input) : E inp .fail = none := E_eq_of_result Result.fail

theorem E_done (inp : Input) (t : Array UInt64) (st : Array UInt8) :
    E inp (.done t st) = some (t, st) := E_eq_of_result (Result.done t st)

theorem run_eq_E (inp : Input) : run inp = E inp (start inp) :=
  (E_eq_of_result (run_result inp)).symm

/-! ## Control characters are sticky -/

/-- The outcome fails, or continues in a state that has seen a control character. -/
def CtrlOK : Outcome → Prop
  | .fail => True
  | .next _ s => s.ctrl = true
  | .done _ _ => False

theorem next_ctrl {inp : Input} {s s' : S} {p : Nat} {b : UInt8} (h : next inp s = some (p, b, s')) :
    s'.ctrl = s.ctrl := by
  unfold next at h; split at h
  · cases h; rfl
  · cases h

theorem stringAt_ctrl {inp : Input} {s s' : S} {p : Nat} (h : stringAt inp s p = some s')
    (hc : s.ctrl = true) : s'.ctrl = true := by
  unfold stringAt at h
  split at h
  · simp only at h
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; simp [pushString, hc]
    · cases h; simp [pushString, hc]
  · cases h

theorem key_ctrl {inp : Input} {s : S} {p : Nat} (hc : s.ctrl = true) : CtrlOK (key inp s p) := by
  unfold key
  cases h1 : stringAt inp s p with
  | none => trivial
  | some s1 =>
    have c1 := stringAt_ctrl h1 hc
    simp only
    cases h2 : next inp s1 with
    | none => trivial
    | some x =>
      obtain ⟨_, b, s2⟩ := x
      have c2 := next_ctrl h2
      simp only
      split
      · trivial
      · cases h3 : next inp s2 with
        | none => trivial
        | some y =>
          obtain ⟨_, _, s3⟩ := y
          have c3 := next_ctrl h3
          simp only [CtrlOK]; rw [c3, c2, c1]

theorem arrayOpen_ctrl {inp : Input} {s : S} {ctx : Nat} (hc : s.ctrl = true) :
    CtrlOK (arrayOpen inp s ctx) := by
  unfold arrayOpen
  cases h : next inp (openScope s ctx) with
  | none => trivial
  | some x =>
    obtain ⟨_, b, s1⟩ := x
    have := next_ctrl h
    simp only [openScope] at this
    simp only
    split <;> simpa [CtrlOK, this] using hc

theorem objectOpen_ctrl {inp : Input} {s : S} {ctx : Nat} (hc : s.ctrl = true) :
    CtrlOK (objectOpen inp s ctx) := by
  unfold objectOpen
  cases h : next inp (openScope s ctx) with
  | none => trivial
  | some x =>
    obtain ⟨_, b, s1⟩ := x
    have := next_ctrl h
    simp only [openScope] at this
    simp only
    split
    · exact key_ctrl (by simpa [this] using hc)
    · split
      · simpa [CtrlOK, this] using hc
      · trivial

theorem value_ctrl {inp : Input} {s : S} {p ctx : Nat} {cont : Ctl} (hc : s.ctrl = true) :
    CtrlOK (value inp s p ctx cont) := by
  unfold value
  simp only
  split
  · split
    · trivial
    · split
      · simpa [CtrlOK, pushNumber] using hc
      · trivial
  · split
    · split
      · trivial
      · rename_i s' h; exact stringAt_ctrl h hc
    · split
      · exact arrayOpen_ctrl hc
      · split
        · exact objectOpen_ctrl hc
        · split
          · trivial
          · split
            · simpa [CtrlOK] using hc
            · trivial

theorem closeScope_ctrl {s : S} {o c : UInt8} (hc : s.ctrl = true) : CtrlOK (closeScope s o c) := by
  unfold closeScope
  simp only
  split
  · simpa [CtrlOK] using hc
  · split <;> simpa [CtrlOK] using hc

theorem step_ctrl (inp : Input) (c : Ctl) (s : S) (hc : s.ctrl = true) : CtrlOK (step inp c s) := by
  cases c with
  | arrValue p => exact value_ctrl hc
  | objValue p => exact value_ctrl hc
  | arrCont =>
    simp only [step]
    cases h : next inp s with
    | none => trivial
    | some x =>
      obtain ⟨_, b, s1⟩ := x
      have c1 := next_ctrl h
      simp only
      split
      · cases h2 : next inp { s1 with count := s1.count + 1 } with
        | none => trivial
        | some y =>
          obtain ⟨_, _, s2⟩ := y
          have c2 := next_ctrl h2
          simp only [CtrlOK]; rw [c2]; simpa [c1] using hc
      · split
        · simpa [CtrlOK, c1] using hc
        · trivial
  | objCont =>
    simp only [step]
    cases h : next inp s with
    | none => trivial
    | some x =>
      obtain ⟨_, b, s1⟩ := x
      have c1 := next_ctrl h
      simp only
      split
      · cases h2 : next inp { s1 with count := s1.count + 1 } with
        | none => trivial
        | some y =>
          obtain ⟨_, b2, s2⟩ := y
          have c2 := next_ctrl h2
          simp only
          split
          · exact key_ctrl (by rw [c2]; simpa [c1] using hc)
          · trivial
      · split
        · simpa [CtrlOK, c1] using hc
        · trivial
  | arrClose => exact closeScope_ctrl hc
  | objClose => exact closeScope_ctrl hc
  | docEnd =>
    simp only [step, hc]
    simp [CtrlOK]

theorem ctrl_none_aux {inp : Input} {o : Outcome} {r : Option (Array UInt64 × Array UInt8)}
    (h : Result inp o r) : CtrlOK o → r = none := by
  induction h with
  | fail => intro; rfl
  | done => intro h; exact h.elim
  | next _ ih =>
    rename_i c s _ _
    intro hc
    exact ih (step_ctrl inp c s hc)

/-- **A control character makes the run fail.** -/
theorem E_ctrl (inp : Input) {c : Ctl} {s : S} (hc : s.ctrl = true) : E inp (.next c s) = none :=
  ctrl_none_aux (E_result inp _) hc

end SimdJson.Proofs.ModelCorrect
