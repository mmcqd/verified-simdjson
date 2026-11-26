import SimdJson.Exe.ParsePhase.WalkInv

/-!
# Parse phase: `.Lexe_used`, a word that is not a string

From `.Lexe_walk` with `x10` below `x11` and a word at `x10` not tagged `"`: the three-way tag
test (`pp_tagtest_block`); a number (`l`, `u`, `d`) skips its value word too.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Generated

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*])

/-- `ccmp x13, x14, #4, ne; ccmp x13, x15, #4, ne; b.ne .Lexe_walk`, after `cmp x13, #'l'`. -/
theorem pp_tagtest_block {prog : Program} {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp} {t : BitVec 64} {ps0 : PState}
    (hpc : s.pc = 0x403cc4#64) (hrun : s.status = .Running)
    (hf7 : prog.fetch 0x403cc4#64 = some (.condCompareReg .W64 true (.gpr 13#5) (.gpr 14#5) 4#4 .NE))
    (hf8 : prog.fetch 0x403cc8#64 = some (.condCompareReg .W64 true (.gpr 13#5) (.gpr 15#5) 4#4 .NE))
    (hf9 : prog.fetch 0x403ccc#64 = some (.bCond .NE (-36#64)))
    (h13 : s.readReg64 (.gpr 13#5) = t) (h14 : s.readReg64 (.gpr 14#5) = 0x75#64)
    (h15 : s.readReg64 (.gpr 15#5) = 0x64#64)
    (hps : s.pstate = (evalAddSub .W64 .SUBS t 108#64).snd.getD ps0)
    (hnext : ∀ u : State,
      u.pc = (if (t == 0x6c#64 || t == 0x75#64 || t == 0x64#64) then 0x403cd0#64 else 0x403ca8#64) →
      u.status = .Running → (∀ r, u.readReg64 r = s.readReg64 r) → u.trace = s.trace →
      u.sp = s.sp → SepWP prog tgt u P post oom) :
    SepWP prog tgt s P post oom := by
  refine pp_step_ccmp hpc hrun hf7 h13 h14 ?_
  refine pp_step_ccmp (x := t) (y := 0x64#64) (by simp) (by simp [hrun]) hf8 (by simp [h13]) (by simp [h15]) ?_
  refine pp_step_bcond (by simp) (by simp [hrun]) hf9 ?_
  have key := pp_tag_test t ps0
  simp only at key
  refine hnext _ ?_ (by simp [hrun]) (by intro r; simp) (by simp) (by simp)
  simp only [State.pc_setPC, State.pstate_setPC, State.pstate_setPState, hps]
  rw [key]
  cases (t == 0x6c#64 || t == 0x75#64 || t == 0x64#64) <;> rfl

/-- The common start of a non-string word: `cmp; b.hs; ldr; lsr; cmp #'"'; b.eq; cmp #'l'`, then
    the tag test. -/
theorem pp_walk_nonstring {post : State → SepProp → Prop} {oom : State → SepProp}
    {tgt : BitVec 64} (s0 u : State) (P : SepProp) (tape w : BitVec 64) (n i acc : Nat)
    (hu : WalkAt s0 tape n i acc u)
    (hlt : (tape + BitVec.ofNat 64 (8 * (n - 1))).ule (tape + BitVec.ofNat 64 (8 * i)) = false)
    (hl : SepLoad64 (tape + BitVec.ofNat 64 (8 * i)) P w)
    (hs : w >>> 56 ≠ 34#64)
    (hnext : ∀ u' : State,
      u'.pc = (if (w >>> 56 == 0x6c#64 || w >>> 56 == 0x75#64 || w >>> 56 == 0x64#64) then
        0x403cd0#64 else 0x403ca8#64) →
      WalkAt s0 tape n (i + 1) acc (u'.setPC ExeLabels.walk) →
      SepWP exeProgram tgt u' P post oom) :
    SepWP exeProgram tgt u P post oom := by
  have hf0 := pp_fetch_tail (pc := 0x403ca8#64) ppt_decode_0x18
  have hf1 := pp_fetch_tail (pc := 0x403cac#64) ppt_decode_0x1c
  have hf2 := pp_fetch_tail (pc := 0x403cb0#64) ppt_decode_0x20
  have hf3 := pp_fetch_tail (pc := 0x403cb4#64) ppt_decode_0x24
  have hf4 := pp_fetch_tail (pc := 0x403cb8#64) ppt_decode_0x28
  have hf5 := pp_fetch_tail (pc := 0x403cbc#64) ppt_decode_0x2c
  have hf6 := pp_fetch_tail (pc := 0x403cc0#64) ppt_decode_0x30
  have hf7 := pp_fetch_tail (pc := 0x403cc4#64) ppt_decode_0x34
  have hf8 := pp_fetch_tail (pc := 0x403cc8#64) ppt_decode_0x38
  have hf9 := pp_fetch_tail (pc := 0x403ccc#64) ppt_decode_0x3c
  have hpc := hu.pc
  have hrun := hu.run
  have h10 := hu.x10
  have h11 := hu.x11
  have h14 := hu.x14
  have h15 := hu.x15
  have h27 := hu.x27
  have ha : tape + BitVec.ofNat 64 (8 * i) + 8#64 = tape + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc, pp_ofNat_8_succ]
  generalize hB : tape + BitVec.ofNat 64 (8 * (n - 1)) = b at *
  generalize tape + BitVec.ofNat 64 (8 * i) = a at *
  generalize exeProgram = prog at *
  sym_block 2
  refine pp_step_ldr_x12_post (by simp) (by simp [hrun]) hf2 (by simp [h10]) hl ?_
  sym_block (hints := "n") 4
  refine pp_tagtest_block (t := w >>> 56) (by simp) (by simp [hrun]) hf7 hf8 hf9 (by regs_simp [])
    (by regs_simp [h14]) (by regs_simp [h15]) (by simp only [State.pstate_setMem,
      State.pstate_setPC, State.pstate_setPState]; exact rfl) ?_
  intro u' hpc' hrun' hreg htr hsp
  refine hnext u' hpc' ⟨by simp, by simp [hrun'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Arm64.State.readReg64_setPC, hreg]; regs_simp [ha]
  · simp only [Arm64.State.readReg64_setPC, hreg]; regs_simp [h11]; exact hB.symm
  · simp only [Arm64.State.readReg64_setPC, hreg]; regs_simp [h14]
  · simp only [Arm64.State.readReg64_setPC, hreg]; regs_simp [h15]
  · simp only [Arm64.State.readReg64_setPC, hreg]; regs_simp [h27]
  · simp [htr, hu.trace]
  · simp [hsp, hu.sp]
  · intro r hr
    obtain ⟨n10, n11, n12, n13, n14, n15, n27⟩ := pp_not_clobber hr
    simp only [Arm64.State.readReg64_setPC, hreg, Arm64.State.readReg64_setMem,
      Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ n10,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ n12, Arm64.State.readReg64_writeReg64_ne _ _ _ _ n13]
    exact hu.regs r hr

/-- **A word that is neither a string nor a number.** -/
theorem pp_walk_other {post : State → SepProp → Prop} {oom : State → SepProp}
    {tgt : BitVec 64} (s0 u : State) (P : SepProp) (tape w : BitVec 64) (n i acc : Nat)
    (hu : WalkAt s0 tape n i acc u)
    (hlt : (tape + BitVec.ofNat 64 (8 * (n - 1))).ule (tape + BitVec.ofNat 64 (8 * i)) = false)
    (hl : SepLoad64 (tape + BitVec.ofNat 64 (8 * i)) P w)
    (hs : w >>> 56 ≠ 34#64)
    (hnum : (w >>> 56 == 0x6c#64 || w >>> 56 == 0x75#64 || w >>> 56 == 0x64#64) = false)
    (hnext : ∀ u', WalkAt s0 tape n (i + 1) acc u' → SepWP exeProgram tgt u' P post oom) :
    SepWP exeProgram tgt u P post oom := by
  refine pp_walk_nonstring s0 u P tape w n i acc hu hlt hl hs ?_
  intro u' hpc' hw
  rw [hnum] at hpc'
  have e : u'.setPC ExeLabels.walk = u' := by
    rw [show ExeLabels.walk = u'.pc by rw [hpc']; rfl]
    exact pp_setPC_self u'
  rw [e] at hw
  exact hnext u' hw

/-- **A number word** (`l`, `u`, `d`): its value word is skipped too. -/
theorem pp_walk_number {post : State → SepProp → Prop} {oom : State → SepProp}
    {tgt : BitVec 64} (s0 u : State) (P : SepProp) (tape w : BitVec 64) (n i acc : Nat)
    (hu : WalkAt s0 tape n i acc u)
    (hlt : (tape + BitVec.ofNat 64 (8 * (n - 1))).ule (tape + BitVec.ofNat 64 (8 * i)) = false)
    (hl : SepLoad64 (tape + BitVec.ofNat 64 (8 * i)) P w)
    (hs : w >>> 56 ≠ 34#64)
    (hnum : (w >>> 56 == 0x6c#64 || w >>> 56 == 0x75#64 || w >>> 56 == 0x64#64) = true)
    (hnext : ∀ u', WalkAt s0 tape n (i + 2) acc u' → SepWP exeProgram tgt u' P post oom) :
    SepWP exeProgram tgt u P post oom := by
  refine pp_walk_nonstring s0 u P tape w n i acc hu hlt hl hs ?_
  intro u' hpc' hw
  rw [hnum, if_pos rfl] at hpc'
  have hf10 := pp_fetch_tail (pc := 0x403cd0#64) ppt_decode_0x40
  have hf11 := pp_fetch_tail (pc := 0x403cd4#64) ppt_decode_0x44
  have hrun : u'.status = .Running := by have := hw.run; simpa using this
  have h10 : u'.readReg64 .x10 = tape + BitVec.ofNat 64 (8 * (i + 1)) := by
    have := hw.x10; simpa using this
  have ha : tape + BitVec.ofNat 64 (8 * (i + 1)) + 8#64 = tape + BitVec.ofNat 64 (8 * (i + 2)) := by
    rw [BitVec.add_assoc, pp_ofNat_8_succ]
  generalize tape + BitVec.ofNat 64 (8 * (i + 1)) = a at *
  generalize exeProgram = prog at *
  sym_block 2
  refine hnext _ ⟨by simp, by simp [hrun], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · regs_simp [h10, ha]
  · have := hw.x11; regs_simp []; simpa using this
  · have := hw.x14; regs_simp []; simpa using this
  · have := hw.x15; regs_simp []; simpa using this
  · have := hw.x27; regs_simp []; simpa using this
  · have := hw.trace; simpa using this
  · have := hw.sp; simpa using this
  · intro r hr
    obtain ⟨n10, n11, n12, n13, n14, n15, n27⟩ := pp_not_clobber hr
    have := hw.regs r hr
    simp only [Arm64.State.readReg64_setPC] at this
    simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ n10]
    exact this

end SimdJson.Exe.ParsePhase
