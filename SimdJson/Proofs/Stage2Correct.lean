import SimdJson.Proofs.Stage2Assembly
import SimdJson.Proofs.Stage2StringEsc
import SimdJson.Proofs.Stage2SlowStringCorrect
import SimdJson.Proofs.Stage2SlowStringBounded

/-!
# `_simdjson_stage2` is correct

The machine code of `asm/stage2.S` (2,540 instructions), run on the output of a successful
Stage 1, returns the number of tape words and a tape that decodes to
`(parseJson input).bind toDom` — the value the RFC 8259 reference parser assigns to the text, as
`simdjson::dom` represents it — or `-1` if there is no such value; it touches no memory outside
its contract and restores the callee-saved registers. The statement, with every definition it
depends on, is in `Stage2Statement.lean` (`Stage2CorrectStatement`).

`pipeline` is the same fact with Stage 1's guarantee in place of Stage 2's precondition
(`PipelineStatement.lean`); together with `SimdJson.Stage1.stage1_correct` and
`SimdJson.Pipeline.stage1_rejects` it covers both kernels.

How the proof is put together (`Stage2Assembly.lean`): the machine code is shown to compute an
executable model (`Model/Stage2.lean`) handler by handler — seventeen handlers, the prologue,
and the routines for long strings and escapes and for numbers — and the model is shown to
compute the reference parser's value (`Stage2ModelCorrect.lean`).
-/

namespace SimdJson.Stage2

open SimdJson.Model.Stage2 (slow_string_correct slow_string_bounded)

/-- **Correctness of `_simdjson_stage2`.** -/
theorem stage2_correct : Stage2CorrectStatement :=
  stage2_correct_from_open (string_slow slow_string_correct slow_string_bounded)

end SimdJson.Stage2

namespace SimdJson.Pipeline

/-- **The two kernels together**: entered with what Stage 1 hands back, Stage 2 returns the
    value of the JSON text. -/
theorem pipeline : PipelineStatement :=
  pipeline_correct SimdJson.Stage2.stage2_correct

end SimdJson.Pipeline
