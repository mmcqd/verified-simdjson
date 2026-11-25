import SimdJson.Exe.Interface
import ProofLib.Process

/-!
# The executable is correct: putting the parts together

* `run_of_phases`: the read phase and the parse phase give `RunStatement`.
* `exe_correct_of`: `FileContentsStatement`, `LoadStatement` and `RunStatement` give
  `ExeCorrectStatement`.
* `exe_correct_with_memory_of`: with `memoryNeeded` bytes the out-of-memory outcome is excluded.
* `exe_correct_standard_of`: the same theorem under the model's full system-call table.
* `valid_inputs_exist`, `valid_inputs_with_stdin`: the precondition is satisfiable, for every
  standard input, with enough memory.
-/

namespace SimdJson.Exe

open Arm64 Arm64.Process ProofLib

namespace Assemble

theorem steps_trans {prog : Program} {s1 s2 s3 : State}
    (h12 : Steps prog s1 s2) (h23 : Steps prog s2 s3) : Steps prog s1 s3 := by
  induction h12 with
  | refl => exact h23
  | step h1 _ ih => exact Steps.step h1 (ih h23)

theorem exeProgram_noHooks : exeProgram.NoHooks :=
  Program.NoHooks.of_eq_none rfl rfl

/-- The four system calls of `syscalls` are handled as in the full table; any other traps. -/
theorem syscalls_refines_standard : SvcRefines syscalls Syscall.standard := by
  intro s
  unfold syscalls Syscall.standard Syscall.dispatch
  generalize s.readReg64 Reg.x8 = x
  by_cases h1 : x = SYS_READ
  · subst h1; exact Or.inl rfl
  by_cases h2 : x = SYS_WRITE
  · subst h2; exact Or.inl rfl
  by_cases h3 : x = SYS_BRK
  · subst h3; exact Or.inl rfl
  by_cases h4 : x = SYS_EXIT_GROUP
  · subst h4; exact Or.inl rfl
  have hnone : List.find? (fun (e : BitVec 64 × (State → State)) => e.1 == x)
      [(SYS_READ, execRead), (SYS_WRITE, execWrite), (SYS_BRK, execBrk),
        (SYS_EXIT_GROUP, execExit)] = none := by
    have e1 : (SYS_READ == x) = false := beq_false_of_ne (Ne.symm h1)
    have e2 : (SYS_WRITE == x) = false := beq_false_of_ne (Ne.symm h2)
    have e3 : (SYS_BRK == x) = false := beq_false_of_ne (Ne.symm h3)
    have e4 : (SYS_EXIT_GROUP == x) = false := beq_false_of_ne (Ne.symm h4)
    simp only [List.find?, e1, e2, e3, e4]
  rw [hnone]
  exact Or.inr ⟨_, rfl⟩

end Assemble

open Assemble

/-- The read phase followed by the parse phase: every `Started` state finishes. -/
theorem run_of_phases (hRead : ReadPhaseStatement)
    (hParse : ∀ inputs s, AtParse inputs s → Finishes inputs s) : RunStatement := by
  intro inputs s0 hs0
  rcases hRead inputs s0 hs0 with hfin | ⟨s, hsteps, hat⟩
  · exact hfin
  · obtain ⟨sf, hsf, hend⟩ := hParse inputs s hat
    exact ⟨sf, steps_trans hsteps hsf, hend⟩

/-- **The executable is correct**, from the file's contents, the loader and the run. -/
theorem exe_correct_of (hFile : FileContentsStatement) (hLoad : LoadStatement)
    (hRun : RunStatement) : ExeCorrectStatement := by
  obtain ⟨img, hparse, hload⟩ := hLoad hFile
  refine ElfRunsTo.intro hparse fun inputs hv => ?_
  obtain ⟨s0, hl, hst⟩ := hload inputs hv
  obtain ⟨sf, hsteps, hend⟩ := hRun inputs s0 hst
  have hsteps' : Steps (Program.pureWithSvc syscalls) s0 sf :=
    hsteps.to_pureWithSvc exeProgram_noHooks
  rcases hend with ⟨code, hcode, hstderr, hcorrect⟩ | ⟨hoom, hmem⟩
  · exact ElfImageRunsTo.of_exitsWith hl ⟨sf, hsteps', Or.inl ⟨code, hcode, rfl⟩⟩
      ⟨rfl, hstderr, hcorrect⟩
  · exact ElfImageRunsTo.of_oom hl hsteps' hoom hmem

/-- **With enough memory, it always answers.** -/
theorem exe_correct_with_memory_of (h : ExeCorrectStatement) : ExeCorrectWithMemoryStatement :=
  ElfRunsTo.mono h (fun _ hi => hi.1) (fun _ _ _ hp => hp)
    (fun _ _ hi ho => absurd hi.2 (Nat.not_le_of_lt ho))

/-- `ExeCorrectStatement` for the model's full system-call table (`Program.pureMem`). -/
def ExeCorrectStandardStatement : Prop :=
  ElfRunsTo elf (fun inputs => inputs.Valid)
    (fun inputs out => out.signal = none ∧ out.stderr = [] ∧
      Correct (toByteArray inputs.stdin) out.exitCode.toNat (toByteArray out.stdout))
    (oom := fun inputs _ => inputs.physMemAvail < memoryNeeded inputs.stdin.length)

theorem exe_correct_standard_of (h : ExeCorrectStatement) : ExeCorrectStandardStatement :=
  ElfRunsTo.mono_svc syscalls_refines_standard h

/-- The precondition is satisfiable. -/
theorem valid_inputs_exist : ∃ inputs : ProcessInputs, inputs.Valid :=
  ⟨{}, (ProcessInputs.check_iff_valid _).1 (by decide)⟩

theorem asm_check_default : ({} : ProcessInputs).check = true := by decide

/-- `ProcessInputs.check` reads neither `stdin` nor `physMemAvail`. -/
theorem asm_check_stdin (stdin : List (BitVec 8)) (m : Nat) :
    ({ stdin := stdin, init := { physMemAvail := m } } : ProcessInputs).check = true := by
  simp only [ProcessInputs.check, ArgsValid.check, ProcessInit.check, AuxvValid.check,
    StackValid.check, FsValid.check, argBytes]
  exact asm_check_default

/-- Every standard input can be given, with enough memory: `Valid` constrains neither `stdin`
    nor `physMemAvail`. -/
theorem valid_inputs_with_stdin (stdin : List (BitVec 8)) :
    ∃ inputs : ProcessInputs, inputs.Valid ∧ inputs.stdin = stdin ∧
      memoryNeeded stdin.length ≤ inputs.physMemAvail :=
  ⟨{ stdin := stdin, init := { physMemAvail := memoryNeeded stdin.length } },
    (ProcessInputs.check_iff_valid _).1 (asm_check_stdin stdin _), rfl,
    Nat.le_refl _⟩

end SimdJson.Exe
