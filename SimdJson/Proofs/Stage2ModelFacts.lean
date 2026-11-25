import SimdJson.Model.Stage2
import SimdJson.Proofs.Stage1Compose

/-!
# Two pure facts about the Stage 2 model

* `run_result` (`RunResultStatement`): the fuel `2 * idx.size + 4` of `run` is always enough.
  The measure is `2 * (idx.size - k) + w ctl` with `w = 1` at `arrCont`, `objCont`, `docEnd`
  and `w = 2` elsewhere: every `step` strictly decreases it (a step that consumes no index —
  a scalar value or a close — moves to a point of smaller weight; every other step consumes at
  least one index), and it is at most `2 * idx.size + 2` at any control point. This holds for
  every `Input`, including arbitrary `idx` arrays: `k` only grows through a bounds-checked read.
* `index_facts` (`IndexFactsStatement`): Stage 1's indices are strictly increasing positions
  inside the input (they are a filter of `List.range input.size`).
-/

namespace SimdJson.Model.Stage2

open SimdJson.Spec

/-! ## The termination measure -/

/-- Weight of a control point in the termination measure. -/
def ctlWeight : Ctl → Nat
  | .arrCont => 1
  | .objCont => 1
  | .docEnd => 1
  | .arrValue _ => 2
  | .objValue _ => 2
  | .arrClose => 2
  | .objClose => 2

theorem ctlWeight_pos (c : Ctl) : 1 ≤ ctlWeight c := by cases c <;> simp [ctlWeight]

theorem ctlWeight_le (c : Ctl) : ctlWeight c ≤ 2 := by cases c <;> simp [ctlWeight]

/-- Steps left, at most: `0` at a final outcome. -/
def measure (inp : Input) : Outcome → Nat
  | .next c s => 2 * (inp.idx.size - s.k) + ctlWeight c
  | _ => 0

theorem next_some {inp : Input} {s : S} {p : Nat} {b : UInt8} {s' : S}
    (h : next inp s = some (p, b, s')) : s.k < inp.idx.size ∧ s'.k = s.k + 1 := by
  unfold next at h
  split at h
  · rename_i hk
    cases h
    exact ⟨hk, rfl⟩
  · cases h

theorem stringAt_some {inp : Input} {s : S} {p : Nat} {s' : S}
    (h : stringAt inp s p = some s') : s.k < inp.idx.size ∧ s'.k = s.k + 1 := by
  unfold stringAt at h
  split at h
  · rename_i hk
    refine ⟨hk, ?_⟩
    simp only at h
    repeat' (first | (cases h; rfl) | (cases h; done) | split at h)
  · cases h

theorem key_bound {inp : Input} {s : S} {p : Nat} {c' : Ctl} {s' : S}
    (h : key inp s p = .next c' s') :
    2 * (inp.idx.size - s'.k) + ctlWeight c' + 4 ≤ 2 * (inp.idx.size - s.k) := by
  unfold key at h
  split at h
  · cases h
  · rename_i s1 h1
    obtain ⟨hk1, hk1'⟩ := stringAt_some h1
    split at h
    · cases h
    · rename_i p2 b2 s2 h2
      obtain ⟨hk2, hk2'⟩ := next_some h2
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i p3 b3 s3 h3
          obtain ⟨hk3, hk3'⟩ := next_some h3
          cases h
          simp only [ctlWeight]
          omega

theorem arrayOpen_bound {inp : Input} {s : S} {ctx : Nat} {c' : Ctl} {s' : S}
    (h : arrayOpen inp s ctx = .next c' s') :
    2 * (inp.idx.size - s'.k) + ctlWeight c' ≤ 2 * (inp.idx.size - s.k) := by
  unfold arrayOpen at h
  split at h
  · cases h
  · rename_i p1 b1 s1 h1
    obtain ⟨hk1, hk1'⟩ := next_some h1
    simp only [openScope] at hk1 hk1'
    split at h
    · cases h
      simp only [ctlWeight]
      omega
    · cases h
      simp only [ctlWeight]
      omega

theorem objectOpen_bound {inp : Input} {s : S} {ctx : Nat} {c' : Ctl} {s' : S}
    (h : objectOpen inp s ctx = .next c' s') :
    2 * (inp.idx.size - s'.k) + ctlWeight c' ≤ 2 * (inp.idx.size - s.k) := by
  unfold objectOpen at h
  split at h
  · cases h
  · rename_i p1 b1 s1 h1
    obtain ⟨hk1, hk1'⟩ := next_some h1
    simp only [openScope] at hk1 hk1'
    split at h
    · have := key_bound h
      simp only at this
      omega
    · split at h
      · cases h
        simp only [ctlWeight]
        omega
      · cases h

theorem value_bound {inp : Input} {s : S} {p ctx : Nat} {cont c' : Ctl} {s' : S}
    (hw : ctlWeight cont = 1) (h : value inp s p ctx cont = .next c' s') :
    2 * (inp.idx.size - s'.k) + ctlWeight c' ≤ 2 * (inp.idx.size - s.k) + 1 := by
  unfold value at h
  simp only at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
        simp only [pushNumber]
        omega
      · cases h
  · split at h
    · split at h
      · cases h
      · rename_i s1 h1
        obtain ⟨hk1, hk1'⟩ := stringAt_some h1
        cases h
        omega
    · split at h
      · have := arrayOpen_bound h
        omega
      · split at h
        · have := objectOpen_bound h
          omega
        · split at h
          · cases h
          · split at h
            · cases h
              dsimp only
              omega
            · cases h

theorem closeScope_bound {s : S} {o c : UInt8} {c' : Ctl} {s' : S}
    (h : closeScope s o c = .next c' s') : s'.k = s.k ∧ ctlWeight c' = 1 := by
  unfold closeScope at h
  simp only at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h
      exact ⟨rfl, rfl⟩

/-- Every step strictly decreases the measure. -/
theorem step_bound {inp : Input} {c : Ctl} {s : S} {c' : Ctl} {s' : S}
    (h : step inp c s = .next c' s') :
    measure inp (.next c' s') < measure inp (.next c s) := by
  simp only [measure]
  cases c with
  | arrValue p =>
    have := value_bound rfl h
    show _ < _ + 2
    omega
  | objValue p =>
    have := value_bound rfl h
    show _ < _ + 2
    omega
  | arrCont =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i p1 b1 s1 h1
      obtain ⟨hk1, hk1'⟩ := next_some h1
      split at h
      · split at h
        · cases h
        · rename_i p2 b2 s2 h2
          obtain ⟨hk2, hk2'⟩ := next_some h2
          cases h
          simp only [ctlWeight] at *
          omega
      · split at h
        · cases h
          simp only [ctlWeight]
          omega
        · cases h
  | objCont =>
    simp only [step] at h
    split at h
    · cases h
    · rename_i p1 b1 s1 h1
      obtain ⟨hk1, hk1'⟩ := next_some h1
      split at h
      · split at h
        · cases h
        · rename_i p2 b2 s2 h2
          obtain ⟨hk2, hk2'⟩ := next_some h2
          split at h
          · have := key_bound h
            simp only [ctlWeight] at *
            omega
          · cases h
      · split at h
        · cases h
          simp only [ctlWeight]
          omega
        · cases h
  | arrClose =>
    obtain ⟨hk, hw⟩ := closeScope_bound h
    show _ < _ + 2
    omega
  | objClose =>
    obtain ⟨hk, hw⟩ := closeScope_bound h
    show _ < _ + 2
    omega
  | docEnd =>
    simp only [step] at h
    split at h
    · cases h
    · cases h

theorem measure_step_le {inp : Input} {c : Ctl} {s : S} {f : Nat}
    (h : measure inp (.next c s) ≤ f + 1) : measure inp (step inp c s) ≤ f := by
  cases hst : step inp c s with
  | fail => exact Nat.zero_le _
  | done _ _ => exact Nat.zero_le _
  | next c' s' =>
    have := step_bound hst
    omega

/-- Fuel at least the measure is enough. -/
theorem iterate_result (inp : Input) :
    ∀ (fuel : Nat) (o : Outcome), measure inp o ≤ fuel → Result inp o (iterate inp fuel o) := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ho
    cases o with
    | fail => exact Result.fail
    | done t st => exact Result.done t st
    | next c s =>
      have := ctlWeight_pos c
      simp only [measure] at ho
      omega
  | succ f ih =>
    intro o ho
    cases o with
    | fail => exact Result.fail
    | done t st => exact Result.done t st
    | next c s =>
      exact Result.next (ih _ (measure_step_le ho))

theorem measure_le (inp : Input) (o : Outcome) : measure inp o ≤ 2 * inp.idx.size + 2 := by
  cases o with
  | fail => exact Nat.zero_le _
  | done _ _ => exact Nat.zero_le _
  | next c s =>
    have := ctlWeight_le c
    simp only [measure]
    omega

/-- **The fuel in `run` is enough.** -/
theorem run_result : RunResultStatement := by
  intro inp
  unfold run
  apply iterate_result
  have := measure_le inp (start inp)
  omega

/-! ## Stage 1's indices -/

/-- **Stage 1's indices are strictly increasing positions inside the input.** -/
theorem index_facts : IndexFactsStatement := by
  intro input
  have hp : List.Pairwise (· < ·)
      ((List.range input.size).filter (SimdJson.Proofs.Stage1Compose.emitAt input.get! {})) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hm : ∀ x ∈ (List.range input.size).filter
      (SimdJson.Proofs.Stage1Compose.emitAt input.get! {}), x < input.size := by
    intro x hx
    exact List.mem_range.mp (List.mem_filter.mp hx).1
  simp only [SimdJson.Proofs.Stage1Compose.stage1IndexGlobal_eq_scan]
  refine ⟨fun i j hij hj => ?_, fun j hj => ?_⟩
  · simp only [List.getElem_toArray]
    exact List.pairwise_iff_getElem.mp hp i j _ _ hij
  · simp only [List.getElem_toArray]
    exact hm _ (List.getElem_mem _)

end SimdJson.Model.Stage2
