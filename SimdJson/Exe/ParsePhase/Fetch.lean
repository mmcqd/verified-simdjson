import ProofLib.GenDecodes
import SimdJson.Exe.Interface

/-!
# Parse phase: fetching the driver's instructions, and the system calls

`exeProgram` is built from `exeDriverWords ++ stage1Words ++ exeGapWords ++ stage2Words ++
exeTailWords`. The driver is the first 104 words (416 bytes); a fetch at an offset inside it only looks at those
bytes, so the fetch lemmas go through a `WordTree` of the driver words alone and never unfold
the kernels' words. The tail subroutine `.Lexe_used` (26 words, at byte offset 15504) gets its
own `WordTree` the same way (`pp_fetch_tail`).

`exeProgram.svc = syscalls`, which agrees with `Syscall.standard` on the calls used here; so
`evalSvc syscalls` (which keeps frozen bytes) is `syscalls` itself there.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated

/-- Balanced `WordTree` for the driver's 104 words. -/
def driverTree : WordTree := WordTree.ofWords exeDriverWords

/-- The driver alone, at the same base. -/
def driverProg : Program := Program.ofWords ExeLabels.textBase exeDriverWords (svc := syscalls)

set_option maxRecDepth 100000 in
theorem driverProg_code_eq : driverProg.code = driverTree.toBytes := by rfl_kernel

set_option maxRecDepth 100000 in
theorem driverTree_size : driverTree.checkSize? = some 104 := by rfl_kernel

set_option maxRecDepth 100000 in
theorem driverBytes_length : (exeDriverWords.flatMap Program.wordToBytesLE).length = 416 := by
  rfl_kernel

private theorem cons4_of_length {α : Type} (l : List α) (h : 4 ≤ l.length) :
    ∃ b0 b1 b2 b3 t, l = b0 :: b1 :: b2 :: b3 :: t := by
  match l, h with
  | b0 :: b1 :: b2 :: b3 :: t, _ => exact ⟨b0, b1, b2, b3, t, rfl⟩

theorem exeProgram_code_eq : exeProgram.code = exeCodeWords.flatMap Program.wordToBytesLE := rfl

/-- The code before the tail subroutine `.Lexe_used`. -/
def preBytes : List (BitVec 8) :=
  (exeDriverWords ++ stage1Words ++ exeGapWords ++ stage2Words).flatMap Program.wordToBytesLE

theorem exeProgram_code :
    exeProgram.code = exeDriverWords.flatMap Program.wordToBytesLE ++
      (stage1Words.flatMap Program.wordToBytesLE ++ exeGapWords.flatMap Program.wordToBytesLE ++
        stage2Words.flatMap Program.wordToBytesLE ++ exeTailWords.flatMap Program.wordToBytesLE) := by
  rw [exeProgram_code_eq, exeCodeWords]
  simp only [List.flatMap_append, List.append_assoc]

theorem exeProgram_code_tail :
    exeProgram.code = preBytes ++ exeTailWords.flatMap Program.wordToBytesLE := by
  rw [exeProgram_code_eq, exeCodeWords, preBytes, List.flatMap_append]

theorem pp_flatMap_wordToBytesLE_length (l : List (BitVec 32)) :
    (l.flatMap Program.wordToBytesLE).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [Program.wordToBytesLE, List.length_cons, List.length_nil]
    omega

set_option maxRecDepth 100000 in
theorem preWords_length :
    (exeDriverWords ++ stage1Words ++ exeGapWords ++ stage2Words).length = 3876 := by
  rfl_kernel

theorem preBytes_length : preBytes.length = 15504 := by
  rw [preBytes, pp_flatMap_wordToBytesLE_length, preWords_length]

theorem readWordOff_transfer {off : Nat} (hoff : off + 4 ≤ 416) :
    exeProgram.readWordOff off = driverProg.readWordOff off := by
  unfold Program.readWordOff
  split
  · rfl
  · have hle : off ≤ (exeDriverWords.flatMap Program.wordToBytesLE).length := by
      rw [driverBytes_length]; omega
    rw [exeProgram_code, List.drop_append_of_le_length hle]
    show _ = (match (exeDriverWords.flatMap Program.wordToBytesLE).drop off with
      | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
      | _ => none)
    have h4 : 4 ≤ ((exeDriverWords.flatMap Program.wordToBytesLE).drop off).length := by
      rw [List.length_drop, driverBytes_length]; omega
    obtain ⟨b0, b1, b2, b3, t, ht⟩ := cons4_of_length _ h4
    rw [ht]
    rfl

theorem exe_hook_none (k : Nat) : exeProgram.hookAtOff? k = none :=
  hookAtOff?_eq_none_of_isNone (fun _ => rfl) (fun _ => rfl) _

theorem driver_hook_none (k : Nat) : driverProg.hookAtOff? k = none :=
  hookAtOff?_eq_none_of_isNone (fun _ => rfl) (fun _ => rfl) _

/-- Fetching from `exeProgram` at `textBase + off` inside the driver, given the decode equation
    produced by `gen_decodes driverTree pp …`. -/
theorem pp_fetch {off : Nat} {inst : Instr} {pc : BitVec 64}
    (h : driverTree.fetchDecodeAt off = some inst)
    (hpc : ExeLabels.textBase + BitVec.ofNat 64 off = pc := by decide)
    (hoff : off + 4 ≤ 416 := by decide) :
    exeProgram.fetch pc = some inst := by
  have hd := fetch_of_wordTree (prog := driverProg) 104 driverProg_code_eq driverTree_size h
    (by omega)
  subst hpc
  have hsub : (ExeLabels.textBase + BitVec.ofNat 64 off - ExeLabels.textBase).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Program.fetch Program.externAt? at hd ⊢
  have hb1 : exeProgram.base = ExeLabels.textBase := rfl
  have hb2 : driverProg.base = ExeLabels.textBase := rfl
  rw [hb1, hsub, exe_hook_none, readWordOff_transfer hoff]
  rw [hb2, hsub, driver_hook_none] at hd
  exact hd

set_option linter.literalFetch false

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes driverTree pp [0x68 → 0x19c]

/-! ## The tail subroutine `.Lexe_used` (after Stage 2) -/

/-- Balanced `WordTree` for the 26 words of `.Lexe_used`. -/
def tailTree : WordTree := WordTree.ofWords exeTailWords

/-- `.Lexe_used` alone, at its own address. -/
def tailProg : Program := Program.ofWords ExeLabels.used exeTailWords (svc := syscalls)

set_option maxRecDepth 100000 in
theorem tailProg_code_eq : tailProg.code = tailTree.toBytes := by rfl_kernel

set_option maxRecDepth 100000 in
theorem tailTree_size : tailTree.checkSize? = some 26 := by rfl_kernel

theorem tail_hook_none (k : Nat) : tailProg.hookAtOff? k = none :=
  hookAtOff?_eq_none_of_isNone (fun _ => rfl) (fun _ => rfl) _

theorem readWordOff_transfer_tail {off : Nat} :
    exeProgram.readWordOff (15504 + off) = tailProg.readWordOff off := by
  unfold Program.readWordOff
  have hm : (15504 + off) % 4 = off % 4 := by omega
  rw [hm]
  split
  · rfl
  · have htc : tailProg.code = exeTailWords.flatMap Program.wordToBytesLE := rfl
    rw [exeProgram_code_tail, ← preBytes_length, List.drop_append, htc,
      List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]

/-- Fetching from `exeProgram` at `ExeLabels.used + off`, given the decode equation produced by
    `gen_decodes tailTree ppt …`. -/
theorem pp_fetch_tail {off : Nat} {inst : Instr} {pc : BitVec 64}
    (h : tailTree.fetchDecodeAt off = some inst)
    (hpc : ExeLabels.used + BitVec.ofNat 64 off = pc := by decide)
    (hoff : off + 4 ≤ 104 := by decide) :
    exeProgram.fetch pc = some inst := by
  have hd := fetch_of_wordTree (prog := tailProg) 26 tailProg_code_eq tailTree_size h
    (by omega)
  subst hpc
  have hsub : (ExeLabels.used + BitVec.ofNat 64 off - ExeLabels.used).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub' : (ExeLabels.used + BitVec.ofNat 64 off - ExeLabels.textBase).toNat = 15504 + off := by
    have e : ExeLabels.used + BitVec.ofNat 64 off - ExeLabels.textBase =
        BitVec.ofNat 64 (15504 + off) := by
      apply BitVec.eq_of_toNat_eq
      simp only [ExeLabels.used, ExeLabels.textBase]
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [BitVec.toNat_ofNat]
      omega
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold Program.fetch Program.externAt? at hd ⊢
  have hb1 : exeProgram.base = ExeLabels.textBase := rfl
  have hb2 : tailProg.base = ExeLabels.used := rfl
  rw [hb1, hsub', exe_hook_none, readWordOff_transfer_tail]
  rw [hb2, hsub, tail_hook_none] at hd
  exact hd

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes tailTree ppt [0x0 → 0x64]

/-! ## System calls -/

theorem pp_evalSvc {s : State} (h : syscalls s = Syscall.standard s) :
    evalSvc syscalls s = syscalls s := by
  have e := evalSvc_standard s
  unfold evalSvc at e ⊢
  rw [h]; exact e

theorem pp_evalInst_svc (s : State) :
    exeProgram.evalInst (.system false 0#16) s = evalSvc syscalls s := rfl

theorem pp_svc_brk {s : State} (h : s.readReg64 .x8 = 214#64) :
    exeProgram.evalInst (.system false 0#16) s = execBrk s := by
  have h1 : syscalls s = execBrk s := by
    simp [syscalls, Syscall.dispatch, SYS_READ, SYS_WRITE, SYS_BRK, SYS_EXIT_GROUP, h]
  have h2 : Syscall.standard s = execBrk s := by
    simp [Syscall.standard, Syscall.standardTable, Syscall.dispatch, Syscall.stdioTable,
      Syscall.fileIoOnlyTable, Syscall.pollTable, Syscall.allocTable, h]
  rw [pp_evalInst_svc, pp_evalSvc (h1.trans h2.symm), h1]

theorem pp_svc_write {s : State} (h : s.readReg64 .x8 = 64#64) :
    exeProgram.evalInst (.system false 0#16) s = execWrite s := by
  have h1 : syscalls s = execWrite s := by
    simp [syscalls, Syscall.dispatch, SYS_READ, SYS_WRITE, SYS_BRK, SYS_EXIT_GROUP, h]
  have h2 : Syscall.standard s = execWrite s := by
    simp [Syscall.standard, Syscall.standardTable, Syscall.dispatch, Syscall.stdioTable,
      SYS_READ, SYS_WRITE, h]
  rw [pp_evalInst_svc, pp_evalSvc (h1.trans h2.symm), h1]

theorem pp_svc_exit {s : State} (h : s.readReg64 .x8 = 94#64) :
    exeProgram.evalInst (.system false 0#16) s = execExit s := by
  have h1 : syscalls s = execExit s := by
    simp [syscalls, Syscall.dispatch, SYS_READ, SYS_WRITE, SYS_BRK, SYS_EXIT_GROUP, h]
  have h2 : Syscall.standard s = execExit s := by
    simp [Syscall.standard, Syscall.standardTable, Syscall.dispatch, Syscall.stdioTable, h]
  rw [pp_evalInst_svc, pp_evalSvc (h1.trans h2.symm), h1]

/-! ## Calls and jumps (not handled by `sym_block`) -/

theorem pp_step_bl {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {a o : BitVec 64} (hpc : s.pc = a) (hrun : s.status = .Running)
    (hfetch : prog.fetch a = some (.bl o))
    (hnext : SepWP prog target_pc ((s.writeReg64 .x30 (a + 4#64)).setPC (a + o)) P post oom) :
    SepWP prog target_pc s P post oom := by
  refine SepWP.step_pure (s' := (s.writeReg64 .x30 (a + 4#64)).setPC (a + o)) hpc hrun hfetch ?_
    rfl hnext
  subst hpc; cases s; rfl

end SimdJson.Exe.ParsePhase
