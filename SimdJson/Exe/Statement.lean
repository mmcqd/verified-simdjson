import Arm64.Trusted.Process
import Arm64.Trusted.Syscalls
import SimdJson.Exe.Spec
import SimdJson.Exe.FileBytes

/-!
# The executable is correct: the statement

One theorem about one file. `elf` is the bytes of `exe/simdjson` (pinned by SHA-256 when this
file is compiled); `ExeCorrectStatement` says what happens when Linux runs it.
-/

namespace SimdJson.Exe

open Arm64 Arm64.Process

set_option maxRecDepth 100000 in
/-- The bytes of the executable `exe/simdjson` (61,440 of them). -/
def elf : List (BitVec 8) :=
  chunked_file_bytes% "../../exe/simdjson" sha256 "61bb28e4a40bd778bca34697cb0447c943c41dc66c424f4f2133bb64d86b8caf"

/-- Bytes as the machine model has them, as the `ByteArray` the specification is about. -/
def toByteArray (bytes : List (BitVec 8)) : ByteArray := ⟨(bytes.map UInt8.ofBitVec).toArray⟩

/-- The system calls the program may make: `read`, `write`, `brk` and `exit_group`, as the
    machine model defines them. Any other is an error. -/
def syscalls : State → State :=
  Syscall.dispatch
    [(SYS_READ, execRead), (SYS_WRITE, execWrite), (SYS_BRK, execBrk), (SYS_EXIT_GROUP, execExit)]

/-- **The executable is correct** (to be proved).

    The file is a well-formed static ELF image, and for every valid way of starting it
    (`ProcessInputs.Valid`: any arguments, environment, stack placement, and any bytes on
    standard input), the process

    * terminates normally, having written nothing to standard error, with the exit status and
      standard output `Correct` asks for — the parsed value of the input if it is JSON, status
      `1` and no output if it is not, status `2` if it is 2 GiB or longer; or
    * stops because the system has no more memory to give it, which can only happen if less
      than `memoryNeeded (length of the input)` bytes were available.

    In particular it never crashes, never loops, never makes a system call other than the four
    of `syscalls`, and never reports a wrong answer. -/
def ExeCorrectStatement : Prop :=
  ElfRunsTo elf (fun inputs => inputs.Valid)
    (fun inputs out =>
      out.signal = none ∧ out.stderr = [] ∧
      Correct (toByteArray inputs.stdin) out.exitCode.toNat (toByteArray out.stdout))
    (oom := fun inputs _ => inputs.physMemAvail < memoryNeeded inputs.stdin.length)
    (prog := Program.pureWithSvc syscalls)

/-- **With enough memory, it always answers** (a corollary, to be proved from
    `ExeCorrectStatement`): given `memoryNeeded n` bytes of memory, the program correctly handles
    every input of `n` bytes. -/
def ExeCorrectWithMemoryStatement : Prop :=
  ElfRunsTo elf
    (fun inputs => inputs.Valid ∧ memoryNeeded inputs.stdin.length ≤ inputs.physMemAvail)
    (fun inputs out =>
      out.signal = none ∧ out.stderr = [] ∧
      Correct (toByteArray inputs.stdin) out.exitCode.toNat (toByteArray out.stdout))
    (prog := Program.pureWithSvc syscalls)

end SimdJson.Exe
