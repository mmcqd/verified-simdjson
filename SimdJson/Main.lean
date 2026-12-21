import SimdJson.Exe.MainProof

/-!
# The main theorems

`simdjson_accepts_json` and `simdjson_rejects_invalid`: the executable `exe/simdjson` parses
JSON correctly. This file has the headline theorems and the single execution wrapper `ExeRunsTo`;
everything else is behind them.

* `JsonGrammar text json` (`Spec/Grammar.lean`): RFC 8259, one rule per production of its grammar.
* `toDom json` (`Format/Tape.lean`): how `simdjson::dom` converts numbers (64-bit integers and
  exact IEEE-754 binary64 doubles).
* `ExeRunsTo`: rests on the machine model (`ElfRunsTo`: the ELF loader, the AArch64 instruction
  semantics, and Linux's `read`, `write`, `brk` and `exit_group`) and on `Exe.elf`, the bytes of
  the file `exe/simdjson`.
* `Exe.decodeOutput` (`Exe/Spec.lean`): the strict rule for reading the output tape.

Companions: `simdjson_refuses_long_text` (2 GiB or more), `simdjson_round_trip` (print a value,
parse it, get it back), and, in `Exe/Theorems.lean`, `Exe.exe_parses_json_or_stops` (with less
memory the program may stop, but it never gives a wrong answer), `Exe.valid_start_exists` (for
every input there is a valid start with enough memory, so `ExeRunsTo` is not about nothing),
`Exe.grammar_unique` (a text has at most one value), and `Format.decimal_rounding` ("nearest
double" means what it should).
-/

namespace SimdJson

open Arm64 Arm64.Process SimdJson.Spec SimdJson.Format

/-- **Running `exe/simdjson` ends cleanly with `exitCode` and `stdout` satisfying `stdoutOk`.**
    Whenever Linux starts the file `exe/simdjson` — in any valid way: any arguments, environment,
    and stack placement — with `stdin` on standard input and at least `memory` bytes of memory
    available, the process terminates normally (it does not crash, hang, or get killed), writes
    nothing to standard error, exits with status `exitCode`, and its standard output satisfies
    `stdoutOk`. -/
def ExeRunsTo (stdin : List UInt8) (memory : Nat)
    (exitCode : Nat) (stdoutOk : ByteArray → Prop) : Prop :=
  ElfRunsTo Exe.elf
    (fun start => start.Valid ∧ Exe.stdinText start = stdin ∧ memory ≤ start.physMemAvail)
    (fun _ result => result.signal = none ∧ result.stderr = [] ∧
      result.exitCode.toNat = exitCode ∧ stdoutOk (Exe.toByteArray result.stdout))
    (prog := Program.pureWithSvc Exe.syscalls)

/-- **`exe/simdjson` accepts every valid representable JSON text and writes its tape.**

    For any byte sequence shorter than 2 GiB that parses under RFC 8259 (`JsonGrammar`) to a
    value `simdjson::dom` can represent (`toDom json = some value`), running `exe/simdjson` with
    `25 * text.length + 2 MiB` of memory exits with status `0` and writes a well-formed tape on
    `stdout` that decodes to `value`. -/
theorem simdjson_accepts_json (text : List UInt8) (json : Json) (value : DomValue)
    (short : text.length < 2 ^ 31)
    (grammar : JsonGrammar text json)
    (dom : toDom json = some value) :
    ExeRunsTo (stdin := text) (memory := 25 * text.length + 2 ^ 21)
      (exitCode := 0) (fun stdout => Exe.decodeOutput stdout = some value) :=
  Exe.every_run_of_answer text _ (Nat.le_of_eq (Exe.memoryNeeded_of_lt short))
    (fun code out => code = 0 ∧ Exe.decodeOutput out = some value)
    fun _ _ ha => Exe.answer_of_json short grammar dom ha

/-- **`exe/simdjson` rejects every invalid or unrepresentable text.**

    For any byte sequence shorter than 2 GiB that either does not match the RFC 8259 grammar or
    contains a number `simdjson::dom` cannot represent (an integer outside `[-2^63, 2^64)` or a
    float rounding to ∞), running `exe/simdjson` with `25 * text.length + 2 MiB` of memory exits
    with status `1` and writes nothing to `stdout`. -/
theorem simdjson_rejects_invalid (text : List UInt8)
    (short : text.length < 2 ^ 31)
    (invalid : ¬ ∃ json value, JsonGrammar text json ∧ toDom json = some value) :
    ExeRunsTo (stdin := text) (memory := 25 * text.length + 2 ^ 21)
      (exitCode := 1) (fun stdout => stdout.size = 0) :=
  Exe.every_run_of_answer text _ (Nat.le_of_eq (Exe.memoryNeeded_of_lt short))
    (fun code out => code = 1 ∧ out.size = 0)
    fun _ _ ha => Exe.answer_of_not_json short invalid ha

/-- **A text of 2 GiB or more is refused**: exit status `2`, nothing on standard output
    (whatever the text is), given 2 GiB and 1 MiB of memory. -/
theorem simdjson_refuses_long_text (text : List UInt8) (long : 2 ^ 31 ≤ text.length) :
    ExeRunsTo (stdin := text) (memory := 2 ^ 31 + 2 ^ 20)
      (exitCode := 2) (fun stdout => stdout.size = 0) :=
  Exe.every_run_of_answer text _ (Nat.le_of_eq (Exe.memoryNeeded_of_le long))
    (fun code out => code = 2 ∧ out.size = 0)
    fun _ _ ha => Exe.answer_of_long long ha

/-- **Print, then parse.** Print any well-formed value as JSON; if the text is shorter than
    2 GiB, running the executable on it writes a tape decoding back to that value. -/
theorem simdjson_round_trip (value : DomValue) (wellFormed : value.WellFormed)
    (short : (printJson value).size < 2 ^ 31) :
    ExeRunsTo (stdin := (printJson value).data.toList)
      (memory := 25 * (printJson value).size + 2 ^ 21)
      (exitCode := 0) (fun stdout => Exe.decodeOutput stdout = some value) := by
  obtain ⟨_, hj, hd⟩ := Exe.print_is_json value wellFormed
  have hlen : (printJson value).data.toList.length = (printJson value).size :=
    (Exe.HeadlineProofs.size_eq_length _).symm
  have short' : (printJson value).data.toList.length < 2 ^ 31 := hlen ▸ short
  exact hlen ▸ simdjson_accepts_json _ _ _ short' hj hd

end SimdJson
