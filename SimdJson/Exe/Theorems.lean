import SimdJson.Proofs.Rfc.Utf8
import SimdJson.Proofs.Rfc.Sound
import SimdJson.Proofs.Rfc.Complete
import SimdJson.Proofs.Rounding
import SimdJson.Proofs.PrintParse
import SimdJson.Exe.HeadlineProofs
import SimdJson.Exe.FileContents
import SimdJson.Exe.Load
import SimdJson.Exe.Kernels
import SimdJson.Exe.TapeSize
import SimdJson.Exe.StringsEnd.Proof
import SimdJson.Exe.ReadPhase
import SimdJson.Exe.ParsePhase
import SimdJson.Exe.Assemble

/-!
# The theorems

The statements of `Headline.lean` and `Statement.lean`, proved outright: this file only puts the
parts together. The ones to read first are `exe_parses_json` (given enough memory, the
executable parses JSON), `exe_parses_json_or_stops` (the same without the assumption about
memory) and `round_trip`.
-/

namespace SimdJson.Exe

open Arm64 Arm64.Process SimdJson.Spec SimdJson.Format

/-- **The reference parser is the grammar**: `parseJson input = some value` exactly when `input`
    is a JSON text (RFC 8259, `JsonGrammar`) denoting `value`. -/
theorem grammar_iff : GrammarStatement := grammar_of utf8_iff grammar_sound grammar_complete

/-- **A JSON text denotes one value**: the grammar never gives a text two values. -/
theorem grammar_unique (text : List UInt8) (a b : Json)
    (ha : JsonGrammar text a) (hb : JsonGrammar text b) : a = b :=
  HeadlineProofs.grammar_functional_list grammar_iff text a b ha hb

/-- **Printing gives a JSON text of the value**: for a well-formed value `v`, `printJson v` is a
    JSON text, and the value it denotes becomes `v` again under `toDom`. -/
theorem print_is_json : PrintStatement := print_parses decimal_rounding nearest_unique

/-! ## The executable -/

/-- **The machine-code theorem**: `exe/simdjson` does what `Correct` asks (stated with the
    reference parser), or stops for lack of memory. -/
theorem exe_correct : ExeCorrectStatement :=
  exe_correct_of file_contents load
    (run_of_phases read_phase
      (parse_phase stage1_in_exe pipeline_in_exe tape_size strings_end))

/-- **Given enough memory, the executable parses JSON.** For every valid start of `exe/simdjson`,
    with any bytes on standard input and at least `memoryNeeded n` bytes of memory for an input
    of `n` bytes, the process terminates normally, writes nothing to standard error, and gives
    the right `Answer`: the value of the input if it is a JSON text (RFC 8259, `JsonGrammar`)
    that `simdjson::dom` can represent, status `1` if it is not, status `2` if it is 2 GiB or
    longer. -/
theorem exe_parses_json : ExeParsesJsonStatement :=
  (exe_parses_json_final utf8_iff grammar_sound grammar_complete exe_correct).1

/-- **The executable parses JSON or stops for lack of memory**: without the assumption about
    memory, the process gives the right `Answer` or stops because the system refused it memory,
    which requires that fewer than `memoryNeeded n` bytes were available. -/
theorem exe_parses_json_or_stops : ExeParsesJsonOrStopsStatement :=
  (exe_parses_json_final utf8_iff grammar_sound grammar_complete exe_correct).2

/-- **Round trip**: for every well-formed value `v` whose JSON text `printJson v` is shorter
    than 2 GiB, running the executable on that text with enough memory exits with status `0`,
    nothing on standard error, and output that decodes to `v`. -/
theorem round_trip : RoundTripStatement :=
  round_trip_final utf8_iff grammar_sound grammar_complete print_is_json exe_correct

/-- The machine-code theorem under the machine model's full system-call table (the program makes
    only the four calls of `syscalls`). -/
theorem exe_correct_standard : ExeCorrectStandardStatement := exe_correct_standard_of exe_correct

/-- The precondition can be met for every input: there is a valid start with any given standard
    input and enough memory. -/
theorem valid_start_exists (stdin : List (BitVec 8)) :
    ∃ inputs : ProcessInputs, inputs.Valid ∧ inputs.stdin = stdin ∧
      memoryNeeded stdin.length ≤ inputs.physMemAvail :=
  valid_inputs_with_stdin stdin

end SimdJson.Exe
