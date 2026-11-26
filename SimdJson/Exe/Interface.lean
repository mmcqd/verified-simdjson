import ProofLib.SepLogic.WP.StepsProcess
import SimdJson.Proofs.PipelineStatement
import SimdJson.Generated.ExeCode
import SimdJson.Exe.Statement
import SimdJson.Exe.StringsEnd

/-!
# The executable is correct: how the proof is divided

`ExeCorrectStatement` (`Statement.lean`) is about a file and the machine model's loader. This
file fixes the intermediate statements between it and the kernels' theorems, so that the parts
can be proved independently:

| statement                  | says                                                                |
|----------------------------|---------------------------------------------------------------------|
| `FileContentsStatement`    | the file holds the code and the tables the theorems are about        |
| `LoadStatement`            | the file parses, and every valid start is a `Started` state          |
| `Stage1InExeStatement`     | `stage1_correct`, for the copy of Stage 1 inside the executable      |
| `PipelineInExeStatement`   | `PipelineStatement`, for the copy of Stage 2 inside the executable   |
| `TapeSizeStatement`        | a tape that holds the input's value fits the tape buffer             |
| `StringsEndStatement`      | the string buffer can be cut where its last string ends (`StringsEnd.lean`) |
| `ReadPhaseStatement`       | `_start` to `.Lexe_parse`: the input is in memory (or exit 2 / OOM)  |
| `ParsePhaseStatement`      | `.Lexe_parse` to the end: the right exit status and output (or OOM)  |
| `RunStatement`             | the two phases together: every `Started` state `Finishes`            |

and then `ExeCorrectStatement` follows from `LoadStatement` and `RunStatement`.

The two "in the executable" statements differ from the kernels' theorems in two ways. The
program is `exeProgram` — the whole code segment, with the program's four system calls — instead
of the kernel's words alone; and the conclusion adds `ProcessFieldsPreserved`: the kernel made
no system call, so the output written so far, the files, the program break and the memory
budget are what they were. (The kernels' theorems alone do not say that.)

Nothing here is trusted: these are intermediate definitions, and a mistake in them shows up as a
statement that cannot be proved (report it; do not patch around it).
-/

namespace SimdJson.Exe

open Arm64 Arm64.Process ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Bridge (inputBytes)
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Bytes)

/-- The program the proofs step through: the executable's code (the driver, Stage 1, Stage 2, the
    driver's subroutine `.Lexe_used`) at the address the file maps it to, with the four system
    calls of `syscalls`. -/
def exeProgram : Program := Program.ofWords ExeLabels.textBase exeCodeWords (svc := syscalls)

/-- Bytes of stack below the initial stack pointer that the proofs own (the kernels need 2,480). -/
abbrev stackOwned : Nat := 4096

/-- The heap is free: nothing is mapped from `from` up to `2^38` (below which no stack can be).
    The program's break never comes near that: it stays below `2^36`. -/
def HeapFree (s : State) (start : BitVec 64) : Prop :=
  ∀ a : BitVec 64, start.toNat ≤ a.toNat → a.toNat < 2 ^ 38 → s.mem.perm a = none

/-- The read-only tables, where the file maps them. -/
def tablesMem : SepProp :=
  stage1LutMem ExeLabels.lut ∗ (ExeLabels.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec)

/-- **What the loader hands over**: the state at `_start` for the process inputs `inputs`. -/
structure Started (inputs : ProcessInputs) (s : State) : Prop where
  pc : s.pc = ExeLabels.start
  running : s.status = .Running
  sp_aligned : s.sp &&& 0xf#64 = 0#64
  brk : s.brk = ExeLabels.imageEnd
  brkStart : s.brkStart = ExeLabels.imageEnd
  physMem : s.physMemAvail = inputs.physMemAvail
  fs : s.fs = initFsState inputs
  trace : s.trace = []
  code : exeProgram.CodeLoaded s.mem
  /-- The tables and `stackOwned` bytes of stack, and whatever else is mapped. -/
  memory : ∃ (stk : List (BitVec 8)) (rest : SepProp), stk.length = stackOwned ∧
    (s.mem ⊨ tablesMem ∗ ((s.sp - BitVec.ofNat 64 stackOwned) ↦ₛ stk) ∗ rest)
  heap : HeapFree s ExeLabels.imageEnd

/-- Size of the input buffer once an input of `n` bytes has been read: the buffer grows 1 MiB
    at a time, whenever fewer than 64 bytes would be left after the input. -/
def bufferSize (n : Nat) : Nat := 2 ^ 20 * ((n + 64) / 2 ^ 20 + 1)

/-- **The state at `.Lexe_parse`**: the whole input, shorter than 2 GiB, is in the buffer at the
    start of the heap, followed by zero bytes to the buffer's end; nothing has been written. -/
structure AtParse (inputs : ProcessInputs) (s : State) : Prop where
  pc : s.pc = ExeLabels.parse
  running : s.status = .Running
  sp_aligned : s.sp &&& 0xf#64 = 0#64
  size : inputs.stdin.length < inputLimit
  x19 : s.readReg64 .x19 = ExeLabels.imageEnd
  x20 : s.readReg64 .x20 = BitVec.ofNat 64 inputs.stdin.length
  x22 : s.readReg64 .x22 = BitVec.ofNat 64 (bufferSize inputs.stdin.length)
  brk : s.brk = ExeLabels.imageEnd + BitVec.ofNat 64 (bufferSize inputs.stdin.length)
  brkStart : s.brkStart = ExeLabels.imageEnd
  /-- The buffer has been paid for. -/
  physMem : s.physMemAvail + bufferSize inputs.stdin.length = inputs.physMemAvail
  trace : s.trace = []
  code : exeProgram.CodeLoaded s.mem
  memory : ∃ (stk : List (BitVec 8)) (rest : SepProp), stk.length = stackOwned ∧
    (s.mem ⊨ tablesMem ∗ ((s.sp - BitVec.ofNat 64 stackOwned) ↦ₛ stk) ∗
      (ExeLabels.imageEnd ↦ₛ
        (inputs.stdin ++ List.replicate (bufferSize inputs.stdin.length - inputs.stdin.length) 0#8)) ∗
      rest)
  heap : HeapFree s (ExeLabels.imageEnd + BitVec.ofNat 64 (bufferSize inputs.stdin.length))

/-- The process has exited with status `code` in state `sf`, as the theorem asks: nothing on
    standard error, and the status and standard output `Correct` for the input. -/
def GoodExit (inputs : ProcessInputs) (code : BitVec 64) (sf : State) : Prop :=
  ProcessOutcome.traceStreamBytes .stderr sf.trace = [] ∧
  Correct (toByteArray inputs.stdin) code.toNat
    (toByteArray (ProcessOutcome.traceStreamBytes .stdout sf.trace))

/-- From `s`, the run ends as the theorem asks: it exits well, or it stops out of memory, having
    had less than `memoryNeeded`. -/
def Finishes (inputs : ProcessInputs) (s : State) : Prop :=
  ∃ sf, Steps exeProgram s sf ∧
    ((∃ code, sf.status = .Exited code ∧ GoodExit inputs code sf) ∨
     (sf.status = .OutOfMemory ∧ inputs.physMemAvail < memoryNeeded inputs.stdin.length))

/-! ## The file and the loader -/

/-- **What is in the file** (to be proved; computation): from file offset `0x1000`, the code
    `exeCodeWords` (the program, Stage 1, Stage 2, the program's subroutine) as little-endian words; from `0x5000`, Stage 1's
    lookup table; from `0xb000`, Stage 2's table block. These are the code segment's and the
    read-only segment's contents at `ExeLabels.textBase`, `ExeLabels.lut` and `ExeLabels.tables`
    (the file maps offset `0x1000` to `textBase`). -/
def FileContentsStatement : Prop :=
  (elf.drop 0x1000).take (4 * exeCodeWords.length) = exeCodeWords.flatMap Program.wordToBytesLE ∧
  (elf.drop 0x5000).take (4 * 6144) = u32Bytes 6144 stage1LutWord ∧
  (elf.drop 0xb000).take Stage2Tables.size = Stage2Tables.tableBytes.map UInt8.toBitVec

/-- **The file loads** (to be proved from `FileContentsStatement`): it is a well-formed image, and every valid start puts
    the machine in a `Started` state. -/
def LoadStatement : Prop :=
  FileContentsStatement →
  ∃ img, ElfImage.parse elf = .ok img ∧
    ∀ inputs : ProcessInputs, inputs.Valid →
      ∃ s0, img.loadState inputs = .ok s0 ∧ Started inputs s0

/-! ## The kernels, inside the executable -/

/-- **Stage 1 inside the executable** (to be proved from `stage1_correct`): the same contract,
    for the copy at `ExeLabels.stage1` running as part of `exeProgram`, and the process fields
    are untouched. -/
def Stage1InExeStatement : Prop :=
  ∀ (c : Stage1.Call) (entry : State)
    (outData : Nat → BitVec 32) (bitmapData : Nat → BitVec 64) (bsStart : BitVec 64)
    (frame : Stage1.Frame),
    c.WellFormed → Stage1.AtEntry ExeLabels.stage1 c entry →
    SepWP exeProgram (Stage1.returnAddress entry) entry
      (Stage1.CallerMemory c outData bitmapData bsStart ∗ Stage1.StackFrame entry.sp frame)
      (fun final memory => ∃ (outData' : Nat → BitVec 32) (bitmapData' : Nat → BitVec 64)
          (frame' : Stage1.Frame),
        (memory ⊢ Stage1.CallerMemory c outData' bitmapData' (firstBsBlockOffset c.input) ∗
          Stage1.StackFrame entry.sp frame') ∧
        Stage1.returnValue final =
          (if ¬ Stage1.ValidUtf8 c.input then -2
           else if Stage1.EndsInsideString c.input then -1
           else ((Stage1.referenceIndices c.input).size : Int)) ∧
        Stage1.HoldsIndices outData' (Stage1.referenceIndices c.input) ∧
        Stage1.HoldsBackslashBitmap bitmapData' c.input ∧
        Stage1.RegistersRestored entry final ∧
        ProcessFieldsPreserved entry final)

/-- **Stage 2 inside the executable** (to be proved from `Pipeline.pipeline`):
    `PipelineStatement` for the copy at `ExeLabels.stage2` running as part of `exeProgram`, and
    the process fields are untouched. -/
def PipelineInExeStatement : Prop :=
  ∀ (c : Stage1.Call) (x : Pipeline.Extra) (entry : State)
    (outData : Nat → BitVec 32) (bitmapData tapeData : Nat → BitVec 64)
    (strData stackData : List (BitVec 8)),
    c.WellFormed →
    isValidUtf8 c.input = true → (stage1IndexGlobal c.input).unclosedString = false →
    Stage1.HoldsIndices outData (Stage1.referenceIndices c.input) →
    Stage1.HoldsBackslashBitmap bitmapData c.input →
    x.padding.length = 64 →
    c.buf.toNat + c.input.size + 128 < 2 ^ 64 →
    c.out.toNat + 4 * (Pipeline.indexCount c + 8) < 2 ^ 64 →
    2 * Pipeline.indexCount c + 2 ≤ x.tapeCap →
    Stage1.blockCount c.input + 1 ≤ c.bitmapCap →
    strData.length = 3 * c.input.size + 64 → stackData.length = Stage2.stackBytes →
    let c2 := Pipeline.stage2Call c x (bitmapData (Stage1.blockCount c.input))
    Stage2.AtEntry ExeLabels.stage2 c2 entry →
    SepWP exeProgram (Stage2.returnAddress entry) entry
      (Pipeline.CallerMemory c x entry.sp outData bitmapData tapeData strData stackData)
      (fun final memory =>
        ∃ (idxData' : Nat → BitVec 32) (tapeData' : Nat → BitVec 64)
          (strData' stackData' : List (BitVec 8)),
          (memory ⊢ Stage2.ReadOnlyMemory c2 ∗
            Stage2.WritableMemory c2 entry.sp idxData' tapeData' strData' stackData' ∗
            Pipeline.Leftover c outData bitmapData) ∧
          strData'.length = 3 * c.input.size + 64 ∧ stackData'.length = Stage2.stackBytes ∧
          Stage2Correct c.input (Stage2.returnValue final) (Stage2.tapeImage tapeData' strData') ∧
          Stage2.HoldsIndices idxData' (Stage1.referenceIndices c.input) ∧
          Stage2.RegistersRestored entry final ∧
          ProcessFieldsPreserved entry final)

/-- **The tape fits** (to be proved; pure). `PipelineStatement` says that the kernel returns a
    number of words `n` and that the first `n` words of the tape buffer hold the value; it does
    not say that `n` is within the buffer. It is: any tape that holds the value of `input` has
    at most two words per structural index, plus the two root words — which is the size the
    caller must provide. (The number of words of a tape is determined by the value it holds,
    and the kernel's own tape is that small.) Stated for inputs shorter than 2 GiB, the only
    ones the program parses: the argument goes through the Stage 2 model, which has that
    limit. -/
def TapeSizeStatement : Prop :=
  ∀ (input : ByteArray) (t : TapeImage) (v : DomValue),
    input.size < inputLimit →
    (parseJson input).bind toDom = some v → t.Holds v →
    t.words.size ≤ 2 * (Stage1.referenceIndices input).size + 2

/-! ## The program around them -/

/-- **Reading the input** (to be proved; `_start` to `.Lexe_parse`): from a `Started` state the
    program either finishes on its own — it exits with status 2 because the input is 2 GiB or
    longer, or the system refuses memory for the buffer — or reaches `.Lexe_parse` with the whole
    input in memory. -/
def ReadPhaseStatement : Prop :=
  ∀ (inputs : ProcessInputs) (s0 : State), Started inputs s0 →
    Finishes inputs s0 ∨ ∃ s, Steps exeProgram s0 s ∧ AtParse inputs s

/-- **Parsing and writing** (to be proved from the three statements above,
    `StringsEndStatement` and `Pipeline.stage1_rejects`; `.Lexe_parse` to the end): the program
    allocates the work area, runs Stage 1 and Stage 2, finds how much of the string buffer is in
    use (`.Lexe_used`), writes the header, the tape and that much of the string buffer, and
    exits — as `Correct` asks, or out of memory. -/
def ParsePhaseStatement : Prop :=
  Stage1InExeStatement → PipelineInExeStatement → TapeSizeStatement → StringsEndStatement →
  ∀ (inputs : ProcessInputs) (s : State), AtParse inputs s → Finishes inputs s

/-- **The whole run**: every `Started` state finishes. -/
def RunStatement : Prop :=
  ∀ (inputs : ProcessInputs) (s0 : State), Started inputs s0 → Finishes inputs s0

end SimdJson.Exe
