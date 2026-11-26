import SimdJson.Exe.ParsePhase.Fetch
import ProofLib.SepLogic.SymBlock.Tactic

/-!
# Parse phase: steps and flag facts for `.Lexe_used`

The walk's two loads (`ldr x12, [x10], #8` and `ldr w13, [x26, x12]`), its two `ccmp`s and the
`b.ne` after them, as `SepWP` step rules that keep the state a write spine; and what the flags
say after the three-way tag test `cmp x13, #'l'; ccmp x13, x14, #4, ne; ccmp x13, x15, #4, ne`.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Generated

set_option linter.literalFetch false

/-- `ldr x12, [x10], #8` -/
theorem pp_step_ldr_x12_post {prog : Program} {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp} {pc a v : BitVec 64}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.ldr .W64 .X64 false (.gpr 12#5) (.PostIndex (.gpr 10#5) 8#64)))
    (h10 : s.readReg64 (.gpr 10#5) = a) (hload : SepLoad64 a P v)
    (hnext : SepWP prog tgt (((s.writeReg64 (.gpr 10#5) (a + 8#64)).writeReg64 (.gpr 12#5) v).setPC
      (pc + 4#64)) P post oom) :
    SepWP prog tgt s P post oom :=
  SepWP.step_ldr64 (ea := a) (wb := some (.gpr 10#5, a + 8#64)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, h10]) hload rfl hnext

/-- `ldr w13, [x26, x12]` -/
theorem pp_step_ldr_w13_reg {prog : Program} {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp} {pc a b : BitVec 64} {v : BitVec 32}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.ldr .W32 .W32 false (.gpr 13#5)
      (.RegOffset (.gpr 26#5) (.gpr 12#5) .UXTX 0)))
    (h26 : s.readReg64 (.gpr 26#5) = a) (h12 : s.readReg64 (.gpr 12#5) = b)
    (hload : SepLoad32 (a + b) P v)
    (hnext : SepWP prog tgt ((s.writeReg64 (.gpr 13#5) (v.zeroExtend 64)).setPC (pc + 4#64))
      P post oom) :
    SepWP prog tgt s P post oom := by
  refine SepWP.step_ldr32 (ea := a + b) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, h26, h12, extendVal]) hload ?_ hnext
  simp [applyWriteback]

theorem pp_setPC_self (s : State) : s.setPC s.pc = s := by cases s; rfl

/-- `ccmp xn, xm, #nzcv, cond` (64-bit, register). -/
theorem pp_step_ccmp {prog : Program} {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp} {pc x y : BitVec 64}
    {rn rm : BitVec 5} {nzcv : BitVec 4} {cond : CondCode}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.condCompareReg .W64 true (.gpr rn) (.gpr rm) nzcv cond))
    (hn : s.readReg64 (.gpr rn) = x) (hm : s.readReg64 (.gpr rm) = y)
    (hnext : SepWP prog tgt ((s.setPState (if ConditionHolds cond s.pstate then
        (evalAddSub .W64 .SUBS x y).snd.getD s.pstate else PState.ofBits4 nzcv)).setPC (pc + 4#64))
      P post oom) :
    SepWP prog tgt s P post oom := by
  refine SepWP.step_pure hpc hrun hfetch ?_ ?_ hnext
  · subst hpc
    rw [pp_setPC_self]
    simp only [Program.evalInst, execInstWithSvc, execCondCompare, State.readReg_w64, hn, hm,
      if_true]
    split
    · simp only [Bool.false_eq_true, if_false, evalAddSub_w64_subs, Option.getD]; rfl
    · rfl
  · split <;> rfl

/-- `b.cond` with the condition left as it is. -/
theorem pp_step_bcond {prog : Program} {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp} {pc off : BitVec 64} {cond : CondCode}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.bCond cond off))
    (hnext : SepWP prog tgt (s.setPC (if ConditionHolds cond s.pstate then pc + off else pc + 4#64))
      P post oom) :
    SepWP prog tgt s P post oom := by
  refine SepWP.step_pure hpc hrun hfetch ?_ ?_ hnext
  · subst hpc
    rw [pp_setPC_self]
    simp only [Program.evalInst, execInstWithSvc]
    split <;> rfl
  · split <;> rfl

/-! ## Flags -/

theorem pp_subs_z (x y : BitVec 64) (ps : PState) :
    ((evalAddSub .W64 .SUBS x y).snd.getD ps).z = (x == y) := by
  rw [evalAddSub_w64_subs]
  exact conditionHolds_eq_subsPState64 x y

/-- The three-way tag test: after `cmp t, #'l'; ccmp t, 'u', #4, ne; ccmp t, 'd', #4, ne`, the
    `ne` condition holds exactly when `t` is none of the three. -/
theorem pp_tag_test (t : BitVec 64) (ps0 : PState) :
    let ps1 := (evalAddSub .W64 .SUBS t 108#64).snd.getD ps0
    let ps2 := if ConditionHolds .NE ps1 then (evalAddSub .W64 .SUBS t 0x75#64).snd.getD ps1
      else PState.ofBits4 4#4
    let ps3 := if ConditionHolds .NE ps2 then (evalAddSub .W64 .SUBS t 0x64#64).snd.getD ps2
      else PState.ofBits4 4#4
    ConditionHolds .NE ps3 = !(t == 0x6c#64 || t == 0x75#64 || t == 0x64#64) := by
  intro ps1 ps2 ps3
  have h1 : ps1.z = (t == 108#64) := pp_subs_z _ _ _
  have h2 : ps2.z = (t == 108#64 || t == 0x75#64) := by
    simp only [ps2, ConditionHolds, h1]
    by_cases h : t = 108#64
    · simp [h, PState.ofBits4]
    · have e := conditionHolds_eq_subsPState64 t 0x75#64
      simp only [ConditionHolds] at e
      simp [h, evalAddSub_w64_subs, e]
  simp only [ps3, ConditionHolds, h2]
  by_cases h : (t == 108#64 || t == 0x75#64) = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, if_false]
    simp only [PState.ofBits4]
    revert h; cases (t == 108#64) <;> cases (t == 0x75#64) <;> simp
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.not_false, if_true, pp_subs_z]
    revert h; cases (t == 108#64) <;> cases (t == 0x75#64) <;> simp

end SimdJson.Exe.ParsePhase
