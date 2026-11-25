import SimdJson.Proofs.Start.RootObj
import SimdJson.Proofs.Start.RootScalar

/-!
# Stage 2: the function's entry (`StartStatement`)

From the entry of `_simdjson_stage2` to the first control point of the model run:

* the prologue (`st_prologue`, `Start/Prologue.lean`): frame, callee-saved registers, the 8
  sentinel indices, the first backslash, the constant registers, the mask block and the jump
  tables; with no indices the function returns `-1` at once;
* the first `NEXT` and the root dispatch (`st_first_spec`, `Start/First.lean`);
* the root value: an array (`st_root_array`), an object (`st_root_object`), a string
  (`st_root_string`), a literal (`st_root_lit_tail`) or a number (`st_root_number`, through the
  contract of `.Lnum_generic`), assembled in `st_root_scalar`.

The contracts of `.Lstring_slow` and `.Lnum_generic` are hypotheses (proved elsewhere).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte initial)

theorem st_start_open (c : Call) (hn : 0 < c.indices.size) :
    (byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) = 0x5b →
      start (inputOf c.input) =
        SimdJson.Model.Stage2.arrayOpen (inputOf c.input) (st_σ1 (inputOf c.input)) 0) ∧
    (byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) = 0x7b →
      start (inputOf c.input) =
        SimdJson.Model.Stage2.objectOpen (inputOf c.input) (st_σ1 (inputOf c.input)) 0) := by
  have hnx : SimdJson.Model.Stage2.next (inputOf c.input) (initial (inputOf c.input)) =
      some (c.indices[0], byte (inputOf c.input) c.indices[0], st_σ1 (inputOf c.input)) :=
    next_some (c := c) (σ := initial (inputOf c.input)) (by simp [initial]; exact hn)
  rw [idx_getD_eq c hn]
  constructor
  · intro hb
    unfold start; rw [hnx]
    simp only [hb, beq_self_eq_true, ↓reduceIte]
  · intro hb
    unfold start; rw [hnx]
    have e1 : (byte (inputOf c.input) c.indices[0] == 0x5b) = false := by simp [hb]
    rw [hb]
    rfl

theorem st_start_empty (c : Call) (hn : c.indices.size = 0) :
    start (inputOf c.input) = .fail := by
  have hnx : SimdJson.Model.Stage2.next (inputOf c.input) (initial (inputOf c.input)) = none :=
    next_none (c := c) (σ := initial (inputOf c.input)) (by show ¬ 0 < c.indices.size; omega)
  unfold start; rw [hnx]

/-- **The prologue and the first token**, given the contracts of `.Lstring_slow` and
    `.Lnum_generic`. -/
theorem stage2_start (hSlow : StringSlowStatement) (hGen : GenericRoutineStatement) :
    StartStatement := by
  intro base c entry idxData tapeData strData stackData r hwf hent hhold hstr hstack hres hcont
  refine st_prologue base c entry idxData tapeData strData stackData r hwf hent hhold hstr hstack
    ?_ ?_
  · intro hn
    rw [st_start_empty c hn] at hres
    exact result_fail hres
  · intro d s hat
    have hn0 := hat.n_pos
    have ho := st_start_open c hn0
    unfold Run
    refine st_first_spec base c entry d s hwf hat ?_ ?_ ?_
    · intro s' hpc hinv hb
      rw [ho.1 hb] at hres hcont
      exact st_root_array base c entry d s' r hwf hpc hinv hb hres hcont
    · intro s' hpc hinv hb
      rw [ho.2 hb] at hres hcont
      exact st_root_object hSlow base c entry d s' r hwf hpc hinv hb hres hcont
    · intro s' hpc hinv hx9 hx10 hb1 hb2
      rw [st_start_scalar c hn0 hb1 hb2] at hres hcont
      exact st_root_scalar hSlow hGen base c entry d s' r _ hwf hpc hinv rfl hx9 hx10 hres hcont

end SimdJson.Stage2
