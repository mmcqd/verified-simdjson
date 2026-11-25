import SimdJson.Spec.Grammar
import SimdJson.Spec.Binary64
import SimdJson.Format.Print
import SimdJson.Exe.Statement

/-!
# The executable parses JSON: the headline statements

`ExeCorrectStatement` (`Statement.lean`) is the theorem the machine-code proof establishes; it
speaks of the reference parser `parseJson`. The statements here say the same thing without it,
in terms of the grammar of RFC 8259 (`JsonGrammar`, `Spec/Grammar.lean`):

* `ExeParsesJsonStatement` — given enough memory, the program always answers, and the answer is
  right (`Answer`);
* `ExeParsesJsonOrStopsStatement` — without the assumption about memory, it answers right or
  stops for lack of memory;
* `RoundTripStatement` — print any value as JSON (`printJson`), run the program on the text, and
  its output decodes to that value.

What has to be read to know what these say:

| what                                   | where                                                   |
|----------------------------------------|---------------------------------------------------------|
| what a JSON text is, and its value     | `JsonGrammar` (`Spec/Grammar.lean`), `Json`, `JsonNumber`, `utf8Encode` (`Spec/Json.lean`) |
| the value as `simdjson::dom` holds it  | `toDom`, `toDomNumber`, `DomValue` (`Format/Tape.lean`)  |
| "the nearest double"                   | `decimalToBinary64` (`Format/Tape.lean`); characterised by `RoundingStatement` (`Spec/Binary64.lean`), so its algorithm need not be read |
| how to read the program's output       | `decodeOutput` (`Exe/Spec.lean`), `decodeTape` (`Format/Tape.lean`); `RoundTripStatement` checks it against `printJson` |
| the file, the machine, Linux           | `elf`, `syscalls` (`Exe/Statement.lean`); `ElfRunsTo`, `ProcessInputs.Valid` (the machine model) |

`parseJson` is not in that list. The statements that connect these to `ExeCorrectStatement` are
pure (`Utf8Statement`, `GrammarSoundStatement`, `GrammarCompleteStatement`, `GrammarStatement`,
`PrintStatement`, and the two of `Spec/Binary64.lean`).
-/

namespace SimdJson.Exe

open Arm64 Arm64.Process SimdJson.Spec SimdJson.Format

/-! ## What the program must answer -/

/-- **The right answer for the text `text`**: an exit status and what is written to standard
    output. There are four cases.

    * `parsed`: the text is JSON (RFC 8259) and `simdjson::dom` can represent its value: status
      `0`, and the output decodes to the value.
    * `unrepresentable`: the text is JSON, but a number in it is out of range (an integer
      outside `[-2^63, 2^64)`, or a non-integer that rounds to an infinity): status `1`, no
      output.
    * `notJson`: the text is not JSON: status `1`, no output.
    * `tooLong`: the text is 2 GiB or longer: status `2`, no output (whatever it contains). -/
inductive Answer (text : List UInt8) : Nat → ByteArray → Prop
  | parsed {json : Json} {value : DomValue} {stdout : ByteArray} :
      text.length < inputLimit → JsonGrammar text json → toDom json = some value →
      decodeOutput stdout = some value → Answer text 0 stdout
  | unrepresentable {json : Json} :
      text.length < inputLimit → JsonGrammar text json → toDom json = none →
      Answer text 1 ByteArray.empty
  | notJson :
      text.length < inputLimit → (∀ json, ¬ JsonGrammar text json) → Answer text 1 ByteArray.empty
  | tooLong : inputLimit ≤ text.length → Answer text 2 ByteArray.empty

/-- Standard input, as the bytes the grammar is about. -/
def stdinText (inputs : ProcessInputs) : List UInt8 := inputs.stdin.map UInt8.ofBitVec

/-- The process ended normally, wrote nothing to standard error, and gave the right answer. -/
def AnswersCorrectly (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  out.signal = none ∧ out.stderr = [] ∧
  Answer (stdinText inputs) out.exitCode.toNat (toByteArray out.stdout)

/-! ## The headline -/

/-- **Given enough memory, the executable parses JSON** (to be proved).

    Let Linux start `exe/simdjson` in any valid way, with any bytes on standard input, and with
    at least `memoryNeeded n` bytes of memory available, where `n` is the length of the input
    (25 bytes per input byte and 2 MiB). Then the process terminates normally, having written
    nothing to standard error, with the right `Answer`: the parsed value if the input is JSON
    that `simdjson::dom` can represent, status `1` if it is not, status `2` if it is 2 GiB or
    longer. -/
def ExeParsesJsonStatement : Prop :=
  ElfRunsTo elf
    (fun inputs => inputs.Valid ∧ memoryNeeded inputs.stdin.length ≤ inputs.physMemAvail)
    AnswersCorrectly
    (prog := Program.pureWithSvc syscalls)

/-- **The executable parses JSON or stops for lack of memory** (to be proved): the same without
    the assumption about memory. The process answers correctly, or it stops because the system
    refused it memory — which can only happen if fewer than `memoryNeeded n` bytes were
    available. It never gives a wrong answer. -/
def ExeParsesJsonOrStopsStatement : Prop :=
  ElfRunsTo elf (fun inputs => inputs.Valid) AnswersCorrectly
    (oom := fun inputs _ => inputs.physMemAvail < memoryNeeded inputs.stdin.length)
    (prog := Program.pureWithSvc syscalls)

/-- **Round trip** (to be proved, from `ExeParsesJsonStatement`). Take any well-formed value
    (`DomValue.WellFormed`: integers in range, finite doubles, UTF-8 strings) whose JSON text
    `printJson v` is shorter than 2 GiB. Run the executable with that text on standard input and
    enough memory. It exits with status `0`, nothing on standard error, and its output decodes
    to `v`. -/
def RoundTripStatement : Prop :=
  ∀ v : DomValue, v.WellFormed → (printJson v).size < inputLimit →
    ElfRunsTo elf
      (fun inputs => inputs.Valid ∧ stdinText inputs = (printJson v).data.toList ∧
        memoryNeeded (printJson v).size ≤ inputs.physMemAvail)
      (fun _ out => out.exitCode = 0 ∧ out.signal = none ∧ out.stderr = [] ∧
        decodeOutput (toByteArray out.stdout) = some v)
      (prog := Program.pureWithSvc syscalls)

/-! ## What connects the headline to the machine-code theorem -/

/-- **The UTF-8 validator is right** (to be proved; pure): the reference validator accepts
    exactly the encodings of sequences of Unicode scalar values. -/
def Utf8Statement : Prop :=
  ∀ input : ByteArray, isValidUtf8 input = true ↔ Grammar.Utf8 input.data.toList

/-- `parseJson` without its UTF-8 check, on a list of bytes. -/
def parseText (s : List UInt8) : Option Json :=
  match parseValue (parseFuel s.length) (skipWs s) with
  | some (value, rest) => if (skipWs rest).isEmpty then some value else none
  | none => none

/-- **The parser accepts only what the grammar allows** (to be proved; pure). -/
def GrammarSoundStatement : Prop :=
  ∀ (s : List UInt8) (value : Json), parseText s = some value → Grammar.JsonText s value

/-- **The parser accepts everything the grammar allows, with the same value** (to be proved;
    pure). This includes that its recursion budget is always enough. -/
def GrammarCompleteStatement : Prop :=
  ∀ (s : List UInt8) (value : Json), Grammar.JsonText s value → parseText s = some value

/-- **The reference parser is right** (to be proved from the three statements above; pure): `parseJson` returns `value` exactly
    when the input is a JSON text denoting `value` by the grammar. In particular a text denotes
    at most one value. -/
def GrammarStatement : Prop :=
  ∀ (input : ByteArray) (value : Json),
    parseJson input = some value ↔ JsonGrammar input.data.toList value

/-- **Printing gives a JSON text of the value** (to be proved; pure): the text `printJson v` of
    a well-formed value is JSON, and the value it denotes becomes `v` again under `toDom`. -/
def PrintStatement : Prop :=
  ∀ v : DomValue, v.WellFormed →
    ∃ json : Json, JsonGrammar (printJson v).data.toList json ∧ toDom json = some v

end SimdJson.Exe
