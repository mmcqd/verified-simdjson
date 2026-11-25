import SimdJson.Exe.MainProof

/-!
# The main theorem

`simdjson_parses_json`: the executable `exe/simdjson` parses JSON correctly. This file has the
theorem and the four short definitions it is stated with; everything else is behind them.

* `IsJson text value` rests on `JsonGrammar` (`Spec/Grammar.lean`: RFC 8259, one rule per
  production of its grammar) and `toDom` (`Format/Tape.lean`: how `simdjson::dom` holds numbers).
* `EveryRun` rests on the machine model (`ElfRunsTo`: the ELF loader, the AArch64 instruction
  semantics, and Linux's `read`, `write`, `brk` and `exit_group`) and on `Exe.elf`, the bytes of
  the file `exe/simdjson`.
* `WritesTape` rests on `Exe.decodeOutput` (`Exe/Spec.lean`), the rule for reading the output.

Companions: `simdjson_round_trip` (print a value, parse it, get it back),
`simdjson_refuses_long_text` (2 GiB or more), and, in `Exe/Theorems.lean`,
`Exe.exe_parses_json_or_stops` (with less memory the program may stop, but it never gives a
wrong answer), `Exe.valid_start_exists` (for every input there is a valid start with enough
memory, so `EveryRun` is not about nothing), `Exe.grammar_unique` (a text has at most one value)
and `Format.decimal_rounding` ("nearest double" means what it should).
-/

namespace SimdJson

open Arm64 Arm64.Process SimdJson.Spec SimdJson.Format

/-- **`text` is JSON, and its value is `value`.** `text` is a JSON text by the grammar of
    RFC 8259 (`JsonGrammar`), and `value` is what it denotes, as `simdjson::dom` holds values:
    integers in `[-2^63, 2^64)` exactly, other numbers as the nearest double (`toDom`). A text
    with a number outside those ranges has no value in this sense. -/
def IsJson (text : List UInt8) (value : DomValue) : Prop :=
  ∃ json : Json, JsonGrammar text json ∧ toDom json = some value

/-- **Every run of the executable ends as `ending` says.** Whenever Linux starts the file
    `exe/simdjson` — in any valid way: any arguments, environment and stack placement — with
    `stdin` on standard input and at least `memory` bytes of memory available, the process
    terminates normally (it does not crash, hang or get killed), writes nothing to standard
    error, and its exit status and standard output are as `ending` says. -/
def EveryRun (stdin : List UInt8) (memory : Nat) (ending : Nat → ByteArray → Prop) : Prop :=
  ElfRunsTo Exe.elf
    (fun start => start.Valid ∧ Exe.stdinText start = stdin ∧ memory ≤ start.physMemAvail)
    (fun _ result => result.signal = none ∧ result.stderr = [] ∧
      ending result.exitCode.toNat (Exe.toByteArray result.stdout))
    (prog := Program.pureWithSvc Exe.syscalls)

/-- The run wrote the tape of `value`: exit status `0`, and standard output is a `simdjson::dom`
    tape that `Exe.decodeOutput` reads as `value`. -/
def WritesTape (value : DomValue) (exitStatus : Nat) (stdout : ByteArray) : Prop :=
  exitStatus = 0 ∧ Exe.decodeOutput stdout = some value

/-- The run rejected its input: exit status `1`, and nothing on standard output. -/
def Rejects (exitStatus : Nat) (stdout : ByteArray) : Prop :=
  exitStatus = 1 ∧ stdout.size = 0

/-- **`exe/simdjson` parses JSON correctly.**

    Take any text shorter than 2 GiB, and run the executable on it with 25 bytes of memory per
    byte of text, plus 2 MiB.

    * If the text is JSON with value `value`, the run writes the tape of `value`.
    * If the text is not JSON, the run rejects it. (So does a JSON text with a number
      `simdjson::dom` cannot hold, which has no value in the sense of `IsJson`.) -/
theorem simdjson_parses_json (text : List UInt8) (short : text.length < 2 ^ 31) :
    let run := EveryRun (stdin := text) (memory := 25 * text.length + 2 ^ 21)
    (∀ value, IsJson text value → run (WritesTape value)) ∧
    ((¬ ∃ value, IsJson text value) → run Rejects) := by
  intro run
  have hmem := Nat.le_of_eq (Exe.memoryNeeded_of_lt short)
  refine ⟨fun value ⟨_, hj, hd⟩ => Exe.every_run_of_answer text _ hmem _
      fun _ _ ha => Exe.answer_of_json short hj hd ha, fun hn => Exe.every_run_of_answer text _ hmem _
      fun _ _ ha => Exe.answer_of_not_json short (fun ⟨_, _, hj, hd⟩ => hn ⟨_, _, hj, hd⟩) ha⟩

/-- **A text of 2 GiB or more is refused**: exit status `2`, nothing on standard output
    (whatever the text is), given 2 GiB and 1 MiB of memory. -/
theorem simdjson_refuses_long_text (text : List UInt8) (long : 2 ^ 31 ≤ text.length) :
    EveryRun (stdin := text) (memory := 2 ^ 31 + 2 ^ 20)
      (fun exitStatus stdout => exitStatus = 2 ∧ stdout.size = 0) := by
  exact Exe.every_run_of_answer text _ (Nat.le_of_eq (Exe.memoryNeeded_of_le long)) _
    fun _ _ ha => Exe.answer_of_long long ha

/-- **Print, then parse.** Print any well-formed value as JSON; if the text is shorter than
    2 GiB, running the executable on it writes the tape of that value. -/
theorem simdjson_round_trip (value : DomValue) (wellFormed : value.WellFormed)
    (short : (printJson value).size < 2 ^ 31) :
    EveryRun (stdin := (printJson value).data.toList)
      (memory := 25 * (printJson value).size + 2 ^ 21) (WritesTape value) := by
  obtain ⟨_, hj, hd⟩ := Exe.print_is_json value wellFormed
  have hlen : (printJson value).data.toList.length = (printJson value).size :=
    (Exe.HeadlineProofs.size_eq_length _).symm
  have short' : (printJson value).data.toList.length < 2 ^ 31 := hlen ▸ short
  exact Exe.every_run_of_answer _ _ (Nat.le_of_eq (hlen ▸ Exe.memoryNeeded_of_lt short')) _
    fun _ _ ha => Exe.answer_of_json short' hj hd ha

end SimdJson
