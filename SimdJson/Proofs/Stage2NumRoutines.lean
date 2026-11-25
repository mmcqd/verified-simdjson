import SimdJson.Proofs.NumRoutines.ElRoutine

/-!
# Stage 2: the number routines meet their contracts

* `el_routine`: `.Leisel_lemire_fast` (`ElRoutineStatement`), given the exact fallback's contract.
  Proof in `NumRoutines/`: `ElTable` (the power-of-five table as loaded), `ElExec`/`ElExec2`
  (symbolic execution, segment by segment, over bit-vector register values), `ElArith`/`ElTail`
  (those values are `elGeneral`'s `Nat`/`Int` quantities: `elMain_eq`), `ElComp` (the segments
  chained), `ElStore`/`Push`/`ElFacts` (the tape words, `Inv` after the push), `ElRoutine`.
-/

namespace SimdJson.Stage2

/-- **`.Leisel_lemire_fast` meets its contract.** -/
theorem el_routine (hFb : FallbackRoutineStatement) : ElRoutineStatement :=
  el_routine_proof hFb

end SimdJson.Stage2
