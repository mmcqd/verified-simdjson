import SimdJson.Proofs.Stage2Glue
import SimdJson.Proofs.Stage2ModelCorrect
import SimdJson.Proofs.Stage2Basic
import SimdJson.Proofs.Stage2ArrLit
import SimdJson.Proofs.Stage2ArrString
import SimdJson.Proofs.Stage2ObjOpen
import SimdJson.Proofs.Stage2ObjCont
import SimdJson.Proofs.Stage2ObjLit
import SimdJson.Proofs.Stage2Start
import SimdJson.Proofs.Stage2NumRoutines
import SimdJson.Proofs.Stage2NumGeneric
import SimdJson.Proofs.Stage2ObjNumber
import SimdJson.Proofs.Stage2Fallback
import SimdJson.Proofs.Pipeline
import SimdJson.Proofs.Stage1Rejects

/-!
# Stage 2: what is proved so far, assembled

The seventeen handler theorems and `StartStatement` add up to `Stage2CorrectStatement`
(`stage2_refines`, `stage2_correct_of_parts` in `Stage2Glue.lean`, with `model_correct` and
`run_result`). This file puts together everything that is proved and names exactly what is
still open, as hypotheses of one theorem:

* `StringSlowStatement` — the routine `.Lstring_slow` (its no-escape half is proved);
* `FbRoundStatement` — the long division of the exact decimal-to-double fallback (the rest of
  the fallback, the Eisel–Lemire routine and the generic number parser are proved from it);
* `ArrNumberStatement` — the array number handler (the object one is proved).

When those three are proved, `stage2_correct_from_open` gives the Stage 2 theorem and
`pipeline_from_open` the statement about both kernels, with no further work.
-/

namespace SimdJson.Stage2

open SimdJson.Proofs

/-- **Stage 2 is correct, given the three statements still open.** -/
theorem stage2_correct_from_open (hSlow : StringSlowStatement) (hRound : FbRoundStatement)
    (hArrNumber : ArrNumberStatement) : Stage2CorrectStatement :=
  have hFb : FallbackRoutineStatement := fallback_routine hRound
  have hEl : ElRoutineStatement := el_routine hFb
  have hGen : GenericRoutineStatement := generic_routine hEl hFb
  stage2_correct_of_parts
    (stage2_refines arr_bad hArrNumber (arr_string hSlow) arr_literal arr_open_array
      (arr_open_object hSlow)
      obj_bad (obj_number hSlow hEl hGen) (obj_string hSlow) (obj_literal hSlow) obj_open_array
      (obj_open_object hSlow)
      arr_cont (obj_cont hSlow) arr_close obj_close doc_end
      (stage2_start hSlow hGen))
    model_correct SimdJson.Model.Stage2.run_result

/-- **The two kernels together, given the same three statements.** -/
theorem pipeline_from_open (hSlow : StringSlowStatement) (hRound : FbRoundStatement)
    (hArrNumber : ArrNumberStatement) : SimdJson.Pipeline.PipelineStatement :=
  SimdJson.Pipeline.pipeline_correct (stage2_correct_from_open hSlow hRound hArrNumber)

end SimdJson.Stage2
