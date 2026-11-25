import SimdJson.Exe.ReadPhase.Fetch

/-!
# Read phase: the system calls of `exeProgram`

`exeProgram.svc = syscalls`, which agrees with `Syscall.standard` on the four calls it serves;
so `evalSvc syscalls` (which keeps frozen bytes) is `syscalls` itself there.
-/

namespace SimdJson.Exe.ReadPhase

open Arm64 ProofLib SimdJson.Generated

theorem rp_evalSvc {s : State} (h : syscalls s = Syscall.standard s) :
    evalSvc syscalls s = syscalls s := by
  have e := evalSvc_standard s
  unfold evalSvc at e ⊢
  rw [h]; exact e

theorem rp_evalInst_svc (s : State) :
    exeProgram.evalInst (.system false 0#16) s = evalSvc syscalls s := rfl

theorem rp_svc_brk {s : State} (h : s.readReg64 .x8 = 214#64) :
    exeProgram.evalInst (.system false 0#16) s = execBrk s := by
  have h1 : syscalls s = execBrk s := by
    simp [syscalls, Syscall.dispatch, SYS_READ, SYS_WRITE, SYS_BRK, SYS_EXIT_GROUP, h]
  have h2 : Syscall.standard s = execBrk s := by
    simp [Syscall.standard, Syscall.standardTable, Syscall.dispatch, Syscall.stdioTable,
      Syscall.fileIoOnlyTable, Syscall.pollTable, Syscall.allocTable, h]
  rw [rp_evalInst_svc, rp_evalSvc (h1.trans h2.symm), h1]

theorem rp_svc_read {s : State} (h : s.readReg64 .x8 = 63#64) :
    exeProgram.evalInst (.system false 0#16) s = execRead s := by
  have h1 : syscalls s = execRead s := by
    simp [syscalls, Syscall.dispatch, SYS_READ, SYS_WRITE, SYS_BRK, SYS_EXIT_GROUP, h]
  have h2 : Syscall.standard s = execRead s := by
    simp [Syscall.standard, Syscall.standardTable, Syscall.dispatch, Syscall.stdioTable, h]
  rw [rp_evalInst_svc, rp_evalSvc (h1.trans h2.symm), h1]

theorem rp_svc_exit {s : State} (h : s.readReg64 .x8 = 94#64) :
    exeProgram.evalInst (.system false 0#16) s = execExit s := by
  have h1 : syscalls s = execExit s := by
    simp [syscalls, Syscall.dispatch, SYS_READ, SYS_WRITE, SYS_BRK, SYS_EXIT_GROUP, h]
  have h2 : Syscall.standard s = execExit s := by
    simp [Syscall.standard, Syscall.standardTable, Syscall.dispatch, Syscall.stdioTable, h]
  rw [rp_evalInst_svc, rp_evalSvc (h1.trans h2.symm), h1]

end SimdJson.Exe.ReadPhase
