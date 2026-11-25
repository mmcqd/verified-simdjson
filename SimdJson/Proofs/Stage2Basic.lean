import ProofLib.GenDecodes
import ProofLib.SepLogic.SymBlock.Tactic
import ProofLib.SepLogic.LoopTactics
import SimdJson.Proofs.Stage2Interface
import SimdJson.Proofs.NeonSteps

/-!
# Stage 2: the failure exit, the epilogue, and the simple handlers

Reusable pieces for the Stage 2 handler proofs:

* `savedCells`, `u64Buf_twelve`: the 12 callee-save slots as explicit cells;
* `frame_fold`: `FrameMemory` is the 2,480-byte stack region `WritableMemory` wants;
* `epilogue_spec`: `.Lepilogue` (restore `x19..x30`, pop, `ret`);
* `fail_exit`: from `.Lfail` the function returns `-1` with `FinalPost … none`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Buf_focus u64Buf_unfocus u64BufRest u64Set)
open SimdJson.Proofs.FlattenAsm (u32Buf u32Bytes)
open SimdJson.Proofs.NeonSteps (lane8 lane64 splat8 zipSimdLanes_16b)

/-- Case-split a `Fin 16` into its 16 literal values. -/
local macro "fin16_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
               k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
             rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
               subst h))

set_option linter.literalFetch false

/-- Evaluate `readReg64` of a state built by `writeReg64` / `setPC` at concrete registers. -/
macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_writeReg64, Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or,
    or_self, $ts,*])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree stage2 [0x160 → 0x1a8]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree stage2 [0x1ac → 0x1f4]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree stage2 [0x9f0 → 0xa80]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree stage2 [0xa90 → 0xa94]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree stage2 [0xb5c → 0xb98]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree stage2 [0x197c → 0x19d8]

/-! ## The callee-save slots as cells -/

/-- The 12 callee-save slots `[fp + 256, fp + 352)`, one cell per register. -/
def savedCells (fp : BitVec 64) (f : Nat → BitVec 64) : SepProp :=
  ((fp + 256#64) ↦₆₄ f 0) ∗ ((fp + 264#64) ↦₆₄ f 1) ∗ ((fp + 272#64) ↦₆₄ f 2) ∗
  ((fp + 280#64) ↦₆₄ f 3) ∗ ((fp + 288#64) ↦₆₄ f 4) ∗ ((fp + 296#64) ↦₆₄ f 5) ∗
  ((fp + 304#64) ↦₆₄ f 6) ∗ ((fp + 312#64) ↦₆₄ f 7) ∗ ((fp + 320#64) ↦₆₄ f 8) ∗
  ((fp + 328#64) ↦₆₄ f 9) ∗ ((fp + 336#64) ↦₆₄ f 10) ∗ ((fp + 344#64) ↦₆₄ f 11)

theorem u64Buf_twelve (fp : BitVec 64) (f : Nat → BitVec 64) :
    u64Buf (fp + 256#64) 12 f = savedCells fp f := by
  simp only [u64Buf, savedCells, sepConj_emp]
  have e : ∀ k : Nat, k < 12 → fp + 256#64 + BitVec.ofNat 64 (8 * k) = fp + BitVec.ofNat 64 (256 + 8 * k) := by
    intro k _; bv_omega
  simp only [BitVec.add_assoc]
  rfl

/-! ## `FrameMemory` is the stack region of `WritableMemory` -/

theorem u64Bytes_succ (n : Nat) (f : Nat → BitVec 64) :
    u64Bytes (n + 1) f = unpack64 (f 0) ++ u64Bytes n (fun i => f (i + 1)) := by
  unfold u64Bytes
  rw [show 8 * (n + 1) = 8 + 8 * n by omega, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [show (8 + i) / 8 = i / 8 + 1 by omega, show (8 + i) % 8 = i % 8 by omega]

theorem u64Buf_eq_bytes (a : BitVec 64) (n : Nat) (f : Nat → BitVec 64) :
    u64Buf a n f = (a ↦ₛ u64Bytes n f) := by
  induction n generalizing a f with
  | zero => simp [u64Buf, u64Bytes, pointsToBytes_nil]
  | succ n ih =>
    rw [u64Bytes_succ, pointsToBytes_append, unpack64_length, ← pointsTo64_eq_pointsToBytes,
      u64Buf, ih]

@[simp] theorem u64Bytes_length (n : Nat) (f : Nat → BitVec 64) : (u64Bytes n f).length = 8 * n := by
  simp [u64Bytes]

theorem pointsToBytes_append_len (a : BitVec 64) (xs ys : List (BitVec 8)) (n : Nat)
    (h : xs.length = n) : (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ ys) := by
  rw [pointsToBytes_append, h]

/-- The 2,480 stack bytes `[entry.sp - 2480, entry.sp)` as `FrameMemory` lays them out. -/
def stackImage (base : BitVec 64) (entry : State) (d : Data) : List (BitVec 8) :=
  d.low ++ (u64Bytes 9 (fun cls => base + arrHandler cls) ++ (d.gapA ++
    (u64Bytes 9 (fun cls => base + objHandler cls) ++ (d.gapB ++ (u64Bytes 12 (savedReg entry) ++
    (u64Bytes 2 d.spill ++ (List.replicate 32 0x00#8 ++ List.replicate 32 0x20#8)))))))

theorem stackImage_length (base : BitVec 64) (c : Call) (entry : State) (d : Data)
    (hd : d.WellSized c) : (stackImage base entry d).length = stackBytes := by
  simp only [stackImage, List.length_append, u64Bytes_length, hd.low, hd.gapA, hd.gapB,
    List.length_replicate]

theorem frame_fold (base : BitVec 64) (c : Call) (entry : State) (d : Data) (hd : d.WellSized c) :
    FrameMemory base entry d = ((entry.sp - BitVec.ofNat 64 stackBytes) ↦ₛ stackImage base entry d) := by
  unfold FrameMemory stackImage
  simp only [u64Buf_eq_bytes]
  rw [pointsToBytes_append_len _ d.low _ 2048 hd.low,
    pointsToBytes_append_len _ (u64Bytes 9 fun cls => base + arrHandler cls) _ 72 (by simp),
    pointsToBytes_append_len _ d.gapA _ 56 hd.gapA,
    pointsToBytes_append_len _ (u64Bytes 9 fun cls => base + objHandler cls) _ 72 (by simp),
    pointsToBytes_append_len _ d.gapB _ 56 hd.gapB,
    pointsToBytes_append_len _ (u64Bytes 12 (savedReg entry)) _ 96 (by simp),
    pointsToBytes_append_len _ (u64Bytes 2 d.spill) _ 16 (by simp)]
  have e0 : entry.sp - 432#64 - 2048#64 = entry.sp - BitVec.ofNat 64 stackBytes := by
    simp only [stackBytes]; bv_omega
  have e1 : entry.sp - BitVec.ofNat 64 stackBytes + BitVec.ofNat 64 2048 = entry.sp - 432#64 := by
    simp only [stackBytes]; bv_omega
  rw [e0, e1]
  have e2 : entry.sp - 432#64 + BitVec.ofNat 64 72 + BitVec.ofNat 64 56 = entry.sp - 432#64 + 128#64 := by
    bv_omega
  have e3 : entry.sp - 432#64 + 128#64 + BitVec.ofNat 64 72 = entry.sp - 432#64 + 200#64 := by
    bv_omega
  have e4 : entry.sp - 432#64 + 200#64 + BitVec.ofNat 64 56 = entry.sp - 432#64 + 256#64 := by
    bv_omega
  have e5 : entry.sp - 432#64 + 256#64 + BitVec.ofNat 64 96 = entry.sp - 432#64 + 352#64 := by
    bv_omega
  have e6 : entry.sp - 432#64 + 352#64 + BitVec.ofNat 64 16 = entry.sp - 432#64 + 368#64 := by
    bv_omega
  have e7 : entry.sp - 432#64 + BitVec.ofNat 64 72 = entry.sp - 432#64 + 72#64 := rfl
  rw [e2, e3, e4, e5, e6, e7]

/-- `LiveMemory` with the callee-save slots pulled to the front. -/
def LiveRest (base : BitVec 64) (c : Call) (entry : State) (d : Data) : SepProp :=
  let fp := entry.sp - 432#64
  ReadOnlyMemory c ∗ u32Buf c.idx (c.indices.size + 8) (idxFinal c) ∗
  u64Buf c.tape c.tapeCap d.tape ∗ (c.strbuf ↦ₛ d.str) ∗
  ((fp - 2048#64) ↦ₛ d.low) ∗
  u64Buf fp 9 (fun cls => base + arrHandler cls) ∗
  ((fp + 72#64) ↦ₛ d.gapA) ∗
  u64Buf (fp + 128#64) 9 (fun cls => base + objHandler cls) ∗
  ((fp + 200#64) ↦ₛ d.gapB) ∗
  u64Buf (fp + 352#64) 2 d.spill ∗
  ((fp + 368#64) ↦ₛ (List.replicate 32 0x00#8 ++ List.replicate 32 0x20#8))

theorem live_split (base : BitVec 64) (c : Call) (entry : State) (d : Data) :
    LiveMemory base c entry d =
      savedCells (entry.sp - 432#64) (savedReg entry) ∗ LiveRest base c entry d := by
  unfold LiveMemory FrameMemory LiveRest
  simp only [u64Buf_twelve]
  ac_rfl

theorem live_fold (base : BitVec 64) (c : Call) (entry : State) (d : Data) (hd : d.WellSized c) :
    LiveMemory base c entry d =
      (ReadOnlyMemory c ∗
        WritableMemory c entry.sp (idxFinal c) d.tape d.str (stackImage base entry d)) := by
  unfold LiveMemory WritableMemory
  rw [frame_fold base c entry d hd]

theorem holdsIndices_idxFinal (c : Call) : HoldsIndices (idxFinal c) c.indices := by
  intro j hj
  simp [idxFinal, hj]

/-! ## `.Lepilogue` -/

/-- `.Lepilogue` (`0x19b4` → saved `lr`): reload `x19..x30` from `[fp + 256, fp + 352)`, pop the
    432-byte frame, `ret`. -/
theorem epilogue_spec (base : BitVec 64) (s : State) (fp : BitVec 64) (f : Nat → BitVec 64)
    (hpc : s.pc = base + Stage2Labels.epilogue) (hrun : s.status = .Running)
    (hsp : s.sp = fp) (halign : fp &&& 0xf#64 = 0#64) :
    SepWP (machineCode base) (f 11) s (savedCells fp f)
      (sepPost (fun sf =>
          sf.readReg64 .x0 = s.readReg64 .x0 ∧
          sf.sp = fp + 432#64 ∧
          sf.readReg64 .x18 = s.readReg64 .x18 ∧
          (∀ i, sf.readVReg128 i = s.readVReg128 i) ∧
          sf.readReg64 .x19 = f 0 ∧ sf.readReg64 .x20 = f 1 ∧ sf.readReg64 .x21 = f 2 ∧
          sf.readReg64 .x22 = f 3 ∧ sf.readReg64 .x23 = f 4 ∧ sf.readReg64 .x24 = f 5 ∧
          sf.readReg64 .x25 = f 6 ∧ sf.readReg64 .x26 = f 7 ∧ sf.readReg64 .x27 = f 8 ∧
          sf.readReg64 .x28 = f 9 ∧ sf.readReg64 .x29 = f 10 ∧ sf.readReg64 .x30 = f 11)
        (savedCells fp f)) := by
  change s.pc = base + 0x19b4#64 at hpc
  have hf0 := stage2_fetch base stage2_decode_0x19b4
  have hf1 := stage2_fetch base stage2_decode_0x19b8
  have hf2 := stage2_fetch base stage2_decode_0x19bc
  have hf3 := stage2_fetch base stage2_decode_0x19c0
  have hf4 := stage2_fetch base stage2_decode_0x19c4
  have hf5 := stage2_fetch base stage2_decode_0x19c8
  have hf6 := stage2_fetch base stage2_decode_0x19cc
  have hf7 := stage2_fetch base stage2_decode_0x19d0
  subst hsp
  show SepWP (stage2WordsProgram base) _ _ _ _
  generalize stage2WordsProgram base = prog at *
  simp only [savedCells]
  sym_block
  wp_done

/-! ## Leaving the function -/

/-- What the epilogue needs about the return value and the memory contents for the model's
    result `r`. -/
def ExitOk (c : Call) (d : Data) (r : Option (Array UInt64 × Array UInt8)) (x0 : BitVec 64) :
    Prop :=
  match r with
  | some (tape, str) =>
    x0.toInt = (tape.size : Int) ∧ (∀ i (h : i < tape.size), d.tape i = (tape[i]).toBitVec) ∧
      (∀ i (h : i < str.size), d.str[i]? = some (str[i]).toBitVec)
  | none => x0.toInt = -1

/-- **Leaving through `.Lepilogue`**: from `pc = base + .Lepilogue` with the frame of `Inv`
    (`sp`, `x18`, `v8..v15`), the live memory, and a return value / memory contents matching `r`,
    the function returns with `FinalPost c entry r`. -/
theorem epilogue_exit (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8))
    (hpc : s.pc = base + Stage2Labels.epilogue) (hrun : s.status = .Running)
    (hsp : s.sp = entry.sp - 432#64) (halign : entry.sp &&& 0xf#64 = 0#64)
    (h18 : s.readReg64 .x18 = entry.readReg64 .x18)
    (hv : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → s.readVReg128 i = entry.readVReg128 i)
    (hd : d.WellSized c) (hres : ExitOk c d r (s.readReg64 .x0)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold Run
  rw [live_split]
  have halign' : (entry.sp - 432#64) &&& 0xf#64 = 0#64 := by bv_decide
  have h := SepWP.frame_sepPost (F := LiveRest base c entry d)
    (epilogue_spec base s (entry.sp - 432#64) (savedReg entry) hpc hrun hsp halign')
  have e : savedReg entry 11 = returnAddress entry := rfl
  rw [e] at h
  refine SepWP.mono h ?_
  intro sf Pf _ _ ⟨⟨h0, hsp', h18', hv', g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29,
    g30⟩, hent⟩
  refine ⟨idxFinal c, d.tape, d.str, stackImage base entry d, ?_, hd.str,
    stackImage_length base c entry d hd, ?_, holdsIndices_idxFinal c, ?_⟩
  · rw [← live_split, live_fold base c entry d hd] at hent
    exact hent
  · unfold ExitOk at hres
    simp only [returnValue, h0]
    exact hres
  · refine ⟨?_, h18'.trans h18, ?_, fun i h1 h2 => (hv' i).trans (hv i h1 h2)⟩
    · rw [hsp']; bv_omega
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        assumption

/-- **The failure exit**: from `.Lfail` with the frame of `Inv`, the function returns `-1`. -/
theorem fail_exit (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (hpc : s.pc = base + Stage2Labels.fail) (hrun : s.status = .Running)
    (hsp : s.sp = entry.sp - 432#64) (halign : entry.sp &&& 0xf#64 = 0#64)
    (h18 : s.readReg64 .x18 = entry.readReg64 .x18)
    (hv : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → s.readVReg128 i = entry.readVReg128 i)
    (hd : d.WellSized c) :
    Run base c entry none s (LiveMemory base c entry d) := by
  have hfront : SepWP (machineCode base) (base + Stage2Labels.epilogue) s (LiveMemory base c entry d)
      (sepPost (fun sm => sm.readReg64 .x0 = (-1 : BitVec 64) ∧ sm.sp = s.sp ∧
          sm.readReg64 .x18 = s.readReg64 .x18 ∧ ∀ i, sm.readVReg128 i = s.readVReg128 i)
        (LiveMemory base c entry d)) := by
    change s.pc = base + 0x19d4#64 at hpc
    show SepWP (stage2WordsProgram base) (base + 0x19b4#64) _ _ _
    have hf0 := stage2_fetch base stage2_decode_0x19d4
    have hf1 := stage2_fetch base stage2_decode_0x19d8
    generalize stage2WordsProgram base = prog at *
    generalize LiveMemory base c entry d = P
    sym_block
    wp_done
  refine SepWP.seq hfront ?_
  intro sm Pm hpcm hrunm ⟨⟨m0, msp, m18, mv⟩, hent⟩
  refine SepWP.weaken_pre hent ?_
  refine epilogue_exit base c entry d sm none hpcm hrunm (msp.trans hsp) halign (m18.trans h18)
    (fun i h1 h2 => (mv i).trans (hv i h1 h2)) hd ?_
  show (sm.readReg64 .x0).toInt = -1
  rw [m0]; decide

/-! ## The statements with the missing alignment hypothesis

`Inv` does not say that the stack pointer is 16-byte aligned, but the ISA model raises an
SP-alignment fault on every load or store whose base register is `sp` (`checkAddrSPAligned`):
the epilogue (`ldp x19, x20, [sp, #256]` …) and `DISPATCH_ARR` (`ldr x12, [sp, x11, lsl #3]`).
`AtEntry` has `sp_aligned`, but `Inv` does not carry it. The handler theorems below are the
statements of `Stage2Interface.lean` with `entry.sp &&& 0xf = 0` as an extra hypothesis; once
`Inv` has an alignment field they give the statements as written. -/

/-- `HandlerStatement` with the entry stack pointer 16-byte aligned. -/
def AlignedHandlerStatement (applies : Input → Ctl → Prop) : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State) (ctl : Ctl) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)),
    entry.sp &&& 0xf#64 = 0#64 →
    c.WellFormed → applies (inputOf c.input) ctl →
    Inv base c entry ctl σ d s →
    Result (inputOf c.input) (step (inputOf c.input) ctl σ) r →
    Continues base c entry r (step (inputOf c.input) ctl σ) →
    Run base c entry r s (LiveMemory base c entry d)

theorem result_done {inp : Input} {t : Array UInt64} {st : Array UInt8}
    {r : Option (Array UInt64 × Array UInt8)}
    (h : Result inp (.done t st) r) : r = some (t, st) := by
  cases h; rfl

theorem result_fail {inp : Input} {r : Option (Array UInt64 × Array UInt8)}
    (h : Result inp .fail r) : r = none := by
  cases h; rfl

/-- `fail_exit` from a state satisfying `Inv` (any control point) once the code is at `.Lfail`. -/
theorem fail_exit_inv {base : BitVec 64} {c : Call} {entry : State} {ctl : Ctl} {σ : S} {d : Data}
    {s : State} (hinv : Inv base c entry ctl σ d s) (halign : entry.sp &&& 0xf#64 = 0#64)
    (hpc : s.pc = base + Stage2Labels.fail) :
    Run base c entry none s (LiveMemory base c entry d) :=
  fail_exit base c entry d s hpc hinv.running hinv.sp halign hinv.x18 hinv.vregs hinv.sized

theorem value_bad (inp : Input) (σ : S) (p ctx : Nat) (cont : Ctl)
    (h : Stage2Tables.valueClass (byte inp p).toNat = 0) :
    SimdJson.Model.Stage2.value inp σ p ctx cont = .fail := by
  simp [SimdJson.Model.Stage2.value, h, SimdJson.Model.Stage2.literalOf]

theorem arr_bad_aligned : AlignedHandlerStatement (arrValueOf [0]) := by
  intro base c entry ctl σ d s r halign _ happ hinv hres _
  cases ctl with
  | arrValue p =>
    simp only [arrValueOf, List.mem_singleton] at happ
    have hstep : step (inputOf c.input) (.arrValue p) σ = .fail := value_bad _ _ _ _ _ happ
    rw [hstep] at hres
    rw [result_fail hres]
    refine fail_exit_inv hinv halign ?_
    rw [hinv.pc]
    simp only [ctlPC, arrHandler, happ]
    rfl
  | _ => simp [arrValueOf] at happ

theorem obj_bad_aligned : AlignedHandlerStatement (objValueOf [0]) := by
  intro base c entry ctl σ d s r halign _ happ hinv hres _
  cases ctl with
  | objValue p =>
    simp only [objValueOf, List.mem_singleton] at happ
    have hstep : step (inputOf c.input) (.objValue p) σ = .fail := value_bad _ _ _ _ _ happ
    rw [hstep] at hres
    rw [result_fail hres]
    refine fail_exit_inv hinv halign ?_
    rw [hinv.pc]
    simp only [ctlPC, objHandler, happ]
    rfl
  | _ => simp [objValueOf] at happ

/-! ## `cmhs.16b` and `umaxp.16b` -/

/-- `cmhs.16b vd, vn, vm`: lane `i` is `0xff` iff `vm[i] ≤ vn[i]` (unsigned). -/
def cmhs16 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true 8 vn vm (fun a b => if BitVec.ule b a then (1#128 <<< 8) - 1#128 else 0#128)

/-- `umaxp.16b vd, vn, vm`. -/
def umaxp16 (vn vm : BitVec 128) : BitVec 128 :=
  match evalSimdThreeSameExt true true 0#2 0b10100#5 0#128 vn vm with
  | .ok v => v
  | .error _ => 0#128

theorem exec_cmhs16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 rm 0b00111#5 rn rd) s =
      (s.writeVReg128 rd (cmhs16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem exec_umaxp16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 rm 0b10100#5 rn rd) s =
      (s.writeVReg128 rd (umaxp16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem step_cmhs16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true true 0#2 rm 0b00111#5 rn rd))
    (hexec : (s.writeVReg128 rd (cmhs16 (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  SimdJson.Proofs.NeonSteps.step_neon_vreg hpc hrun hfetch (fun svc => exec_cmhs16 svc rm rn rd s)
    hexec hnext

theorem step_umaxp16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true true 0#2 rm 0b10100#5 rn rd))
    (hexec : (s.writeVReg128 rd (umaxp16 (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  SimdJson.Proofs.NeonSteps.step_neon_vreg hpc hrun hfetch (fun svc => exec_umaxp16 svc rm rn rd s)
    hexec hnext

theorem intToSimdLane_max8 (x y : BitVec 128) :
    intToSimdLane 8 (max (simdLaneUInt 8 x) (simdLaneUInt 8 y)) =
      if (x &&& 255#128).ule (y &&& 255#128) then y &&& 255#128 else x &&& 255#128 := by
  have hm : (1#128 <<< 8) - 1#128 = 255#128 := by decide
  have hofi : ∀ z : BitVec 128, BitVec.ofInt 128 (Int.ofNat z.toNat) = z := fun z => by
    rw [show Int.ofNat z.toNat = (z.toNat : Int) from rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  simp only [intToSimdLane, simdLaneUInt, hm, Int.max_def]
  by_cases h : (x &&& 255#128).toNat ≤ (y &&& 255#128).toNat
  · have hu : (x &&& 255#128).ule (y &&& 255#128) = true := by
      simp only [BitVec.ule, decide_eq_true_eq]; exact h
    rw [hu, if_pos rfl]
    split
    · rw [hofi]; bv_decide
    · rename_i h'; exact absurd (Int.ofNat_le.mpr h) h'
  · have hu : (x &&& 255#128).ule (y &&& 255#128) = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not]; exact h
    rw [hu]
    simp only [Bool.false_eq_true, if_false]
    split
    · rename_i h'; exact absurd (Int.ofNat_le.mp h') h
    · rw [hofi]; bv_decide

theorem umaxp16_low_eq_zero (a b : BitVec 128) :
    (umaxp16 a b).truncate 64 = 0#64 ↔ a = 0#128 := by
  have e : umaxp16 a b = (List.range 16).foldl (fun acc i =>
        let src := if i < 8 then a else b
        let j := if i < 8 then i else i - 8
        acc ||| (intToSimdLane 8 (max (simdLaneUInt 8 (getSimdLane src 8 (2 * j)))
          (simdLaneUInt 8 (getSimdLane src 8 (2 * j + 1)))) <<< (i * 8))) 0#128 := rfl
  rw [e]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil, intToSimdLane_max8, getSimdLane, Nat.reduceLT, ite_true, ite_false, Nat.reduceMul,
    Nat.reduceAdd, Nat.reduceSub, Nat.lt_irrefl]
  bv_decide

theorem step_cmhs16_at {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true true 0#2 rm 0b00111#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (cmhs16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hn hm hk
  exact step_cmhs16 hpc hrun hfetch (by rw [BitVec.add_assoc]) hnext

theorem step_umaxp16_at {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true true 0#2 rm 0b10100#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (umaxp16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hn hm hk
  exact step_umaxp16 hpc hrun hfetch (by rw [BitVec.add_assoc]) hnext

theorem step_fmovXD_at {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.fmovGprVec true 1#2 0#2 6#3 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) (lane64 a 0)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine SimdJson.Proofs.NeonSteps.step_fmovXD hpc hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]

theorem cmhs16_ctrl (v : BitVec 128) :
    cmhs16 (splat8 0x1f#8) v = 0#128 ↔ ∀ i : Fin 16, ¬ (lane8 v i).toNat < 0x20 := by
  have hl : ∀ i : Fin 16, ((lane8 v i).toNat < 0x20) ↔ (lane8 v i < 0x20#8) := fun i => by
    rw [BitVec.lt_def]; rfl
  simp only [hl]
  rw [cmhs16, zipSimdLanes_16b]
  simp only [SimdJson.Proofs.NeonSteps.pack16, splat8]
  constructor
  · intro h i
    fin16_cases i <;> simp only [lane8, Nat.reduceMul] <;> bv_decide
  · intro h
    have hh : ∀ k (hk : k < 16), ¬ (v >>> (k * 8)).truncate 8 < 32#8 := fun k hk => h ⟨k, hk⟩
    have h0 := hh 0 (by decide)
    have h1 := hh 1 (by decide)
    have h2 := hh 2 (by decide)
    have h3 := hh 3 (by decide)
    have h4 := hh 4 (by decide)
    have h5 := hh 5 (by decide)
    have h6 := hh 6 (by decide)
    have h7 := hh 7 (by decide)
    have h8 := hh 8 (by decide)
    have h9 := hh 9 (by decide)
    have h10 := hh 10 (by decide)
    have h11 := hh 11 (by decide)
    have h12 := hh 12 (by decide)
    have h13 := hh 13 (by decide)
    have h14 := hh 14 (by decide)
    have h15 := hh 15 (by decide)
    simp only [Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    clear hh h hl
    bv_decide

/-- The control-character test of `.Ldocument_end` (`cmhs`, `umaxp`, `fmov x9, d25`): `x9 = 0`
    iff no lane of `v25` is below `0x20`. -/
theorem ctrl_test_zero (v : BitVec 128) :
    lane64 (umaxp16 (cmhs16 (splat8 0x1f#8) v) (cmhs16 (splat8 0x1f#8) v)) 0 = 0#64 ↔
      ∀ i : Fin 16, ¬ (lane8 v i).toNat < 0x20 := by
  rw [← cmhs16_ctrl, ← umaxp16_low_eq_zero _ (cmhs16 (splat8 0x1f#8) v)]
  simp [lane64]

/-! ## Two tape cells at once -/

/-- `u64Buf a cap f` without cells `0` and `m` (`1 ≤ m < cap`). -/
def TwoRest (a : BitVec 64) (cap m : Nat) (f : Nat → BitVec 64) : SepProp :=
  u64Buf (a + 8#64) (m - 1) (fun i => f (i + 1)) ∗
    u64Buf (a + BitVec.ofNat 64 (8 * (m + 1))) (cap - (m + 1)) (fun i => f (m + 1 + i))

theorem u64Buf_two_unfocus (a : BitVec 64) (cap m : Nat) (f : Nat → BitVec 64) (w0 wm : BitVec 64)
    (hm1 : 1 ≤ m) (hm : m < cap) :
    ((a + BitVec.ofNat 64 (8 * m)) ↦₆₄ wm) ∗ (a ↦₆₄ w0) ∗ TwoRest a cap m f =
      u64Buf a cap (u64Set
        (u64Set f 0 w0) m wm) := by
  rw [← u64Buf_unfocus a cap m _ wm hm]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [u64BufRest, TwoRest, u64Buf, Nat.add_sub_cancel]
  have e1 : (fun i => u64Set f 0 w0 (i + 1)) = (fun i => f (i + 1)) := by
    funext i; simp [u64Set]
  have e2 : (fun i => u64Set f 0 w0 (m' + 1 + 1 + i)) =
      (fun i => f (m' + 1 + 1 + i)) := by
    funext i; simp [u64Set]
  have e3 : u64Set f 0 w0 0 = w0 := by
    simp [u64Set]
  rw [e1, e2, e3, sepConj_assoc]

theorem u64Buf_two_focus (a : BitVec 64) (cap m : Nat) (f : Nat → BitVec 64)
    (hm1 : 1 ≤ m) (hm : m < cap) :
    u64Buf a cap f = ((a + BitVec.ofNat 64 (8 * m)) ↦₆₄ f m) ∗ (a ↦₆₄ f 0) ∗ TwoRest a cap m f := by
  rw [u64Buf_two_unfocus a cap m f (f 0) (f m) hm1 hm]
  congr 1
  funext i
  simp only [u64Set]
  by_cases h1 : i = m
  · subst h1; simp
  · by_cases h2 : i = 0
    · subst h2; simp [h1]
    · simp [h1, h2]

/-! ## `.Ldocument_end` at the machine level -/

/-- Registers `.Ldocument_end` leaves alone on every path (it writes `x0`, `x4`, `x9`, `x10`,
    `v25` and the flags). -/
def DocEndKeeps (s sm : State) : Prop :=
  sm.sp = s.sp ∧ sm.readReg64 .x18 = s.readReg64 .x18 ∧
    ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → sm.readVReg128 i = s.readVReg128 i

/-- `ctrlWord v` is what `x9` holds after the control-character test on `v25 = v`. -/
abbrev ctrlWord (v : BitVec 128) : BitVec 64 :=
  lane64 (umaxp16 (cmhs16 (splat8 0x1f#8) v) (cmhs16 (splat8 0x1f#8) v)) 0

/-- `.Ldocument_end`, `x2 ≠ x3`: straight to `.Lfail`. -/
theorem doc_end_front_short (base : BitVec 64) (s : State) (P : SepProp) (x2 x3 : BitVec 64)
    (hpc : s.pc = base + Stage2Labels.document_end) (hrun : s.status = .Running)
    (h2 : s.readReg64 .x2 = x2) (h3 : s.readReg64 .x3 = x3) (hne : x2 ≠ x3) :
    SepWP (machineCode base) (base + Stage2Labels.fail) s P (sepPost (DocEndKeeps s) P) := by
  change s.pc = base + 0x197c#64 at hpc
  show SepWP (stage2WordsProgram base) (base + 0x19d4#64) _ _ _
  have hf0 := stage2_fetch base stage2_decode_0x197c
  have hf1 := stage2_fetch base stage2_decode_0x1980
  generalize stage2WordsProgram base = prog at *
  unfold DocEndKeeps
  sym_block
  wp_done

/-- `.Ldocument_end`, `x2 = x3` but some string byte was a control character: `.Lfail`. -/
theorem doc_end_front_ctrl (base : BitVec 64) (s : State) (P : SepProp) (x2 : BitVec 64)
    (hpc : s.pc = base + Stage2Labels.document_end) (hrun : s.status = .Running)
    (h2 : s.readReg64 .x2 = x2) (h3 : s.readReg64 .x3 = x2)
    (hv24 : s.readVReg128 24#5 = splat8 0x1f#8)
    (hctrl : ctrlWord (s.readVReg128 25#5) ≠ 0#64) :
    SepWP (machineCode base) (base + Stage2Labels.fail) s P (sepPost (DocEndKeeps s) P) := by
  change s.pc = base + 0x197c#64 at hpc
  show SepWP (stage2WordsProgram base) (base + 0x19d4#64) _ _ _
  have hf0 := stage2_fetch base stage2_decode_0x197c
  have hf1 := stage2_fetch base stage2_decode_0x1980
  have hf2 := stage2_fetch base stage2_decode_0x1984
  have hf3 := stage2_fetch base stage2_decode_0x1988
  have hf4 := stage2_fetch base stage2_decode_0x198c
  have hf5 := stage2_fetch base stage2_decode_0x1990
  generalize stage2WordsProgram base = prog at *
  unfold DocEndKeeps
  sym_block
  refine step_cmhs16_at (k := 0x1984#64) (k' := 0x1988#64) (a := splat8 0x1f#8)
    (b := s.readVReg128 25#5) (by simp) (by simp [hrun]) hf2 (by simp [hv24]) (by simp) rfl ?_
  refine step_umaxp16_at (k := 0x1988#64) (k' := 0x198c#64)
    (a := cmhs16 (splat8 0x1f#8) (s.readVReg128 25#5))
    (b := cmhs16 (splat8 0x1f#8) (s.readVReg128 25#5)) (by simp) (by simp [hrun]) hf3
    (by simp) (by simp) rfl ?_
  refine step_fmovXD_at (k := 0x198c#64) (k' := 0x1990#64)
    (a := umaxp16 (cmhs16 (splat8 0x1f#8) (s.readVReg128 25#5))
      (cmhs16 (splat8 0x1f#8) (s.readVReg128 25#5))) (by simp) (by simp [hrun]) hf4
    (by decide) (by simp) rfl ?_
  sym_block
  wp_done

/-- `.Ldocument_end`, success: write the root words `tape[x4] = 'r' << 56`,
    `tape[0] = 'r' << 56 | nwords`, return `nwords = (x4 - x17) / 8 + 1`. -/
theorem doc_end_front_ok (base : BitVec 64) (s : State) (R : SepProp) (x2 a t v0 v1 : BitVec 64)
    (hpc : s.pc = base + Stage2Labels.document_end) (hrun : s.status = .Running)
    (h2 : s.readReg64 .x2 = x2) (h3 : s.readReg64 .x3 = x2) (h4 : s.readReg64 .x4 = a)
    (h17 : s.readReg64 .x17 = t) (hv24 : s.readVReg128 24#5 = splat8 0x1f#8)
    (hctrl : ctrlWord (s.readVReg128 25#5) = 0#64) :
    SepWP (machineCode base) (base + Stage2Labels.epilogue) s ((a ↦₆₄ v0) ∗ (t ↦₆₄ v1) ∗ R)
      (sepPost (fun sm => DocEndKeeps s sm ∧ sm.readReg64 .x0 = (a - t) >>> 3 + 1#64)
        ((a ↦₆₄ 0x7200000000000000#64) ∗
          (t ↦₆₄ (0x7200000000000000#64 ||| ((a - t) >>> 3 + 1#64))) ∗ R)) := by
  change s.pc = base + 0x197c#64 at hpc
  show SepWP (stage2WordsProgram base) (base + 0x19b4#64) _ _ _
  have hf0 := stage2_fetch base stage2_decode_0x197c
  have hf1 := stage2_fetch base stage2_decode_0x1980
  have hf2 := stage2_fetch base stage2_decode_0x1984
  have hf3 := stage2_fetch base stage2_decode_0x1988
  have hf4 := stage2_fetch base stage2_decode_0x198c
  have hf5 := stage2_fetch base stage2_decode_0x1990
  have hf6 := stage2_fetch base stage2_decode_0x1994
  have hf7 := stage2_fetch base stage2_decode_0x1998
  have hf8 := stage2_fetch base stage2_decode_0x199c
  have hf9 := stage2_fetch base stage2_decode_0x19a0
  have hf10 := stage2_fetch base stage2_decode_0x19a4
  have hf11 := stage2_fetch base stage2_decode_0x19a8
  have hf12 := stage2_fetch base stage2_decode_0x19ac
  have hf13 := stage2_fetch base stage2_decode_0x19b0
  generalize stage2WordsProgram base = prog at *
  unfold DocEndKeeps
  sym_block
  refine step_cmhs16_at (k := 0x1984#64) (k' := 0x1988#64) (a := splat8 0x1f#8)
    (b := s.readVReg128 25#5) (by simp) (by simp [hrun]) hf2 (by simp [hv24]) (by simp) rfl ?_
  refine step_umaxp16_at (k := 0x1988#64) (k' := 0x198c#64)
    (a := cmhs16 (splat8 0x1f#8) (s.readVReg128 25#5))
    (b := cmhs16 (splat8 0x1f#8) (s.readVReg128 25#5)) (by simp) (by simp [hrun]) hf3
    (by simp) (by simp) rfl ?_
  refine step_fmovXD_at (k := 0x198c#64) (k' := 0x1990#64)
    (a := umaxp16 (cmhs16 (splat8 0x1f#8) (s.readVReg128 25#5))
      (cmhs16 (splat8 0x1f#8) (s.readVReg128 25#5))) (by simp) (by simp [hrun]) hf4
    (by decide) (by simp) rfl ?_
  sym_block
  wp_done

/-! ## Pure facts -/

theorem size_le_of_increasing (idx : Array Nat) (L : Nat)
    (hinc : ∀ (i j : Nat) (hij : i < j) (hj : j < idx.size), idx[i]'(Nat.lt_trans hij hj) < idx[j])
    (hlt : ∀ (j : Nat) (hj : j < idx.size), idx[j] < L) : idx.size ≤ L := by
  have hge : ∀ j (hj : j < idx.size), j ≤ idx[j] := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := hinc j (j + 1) (by omega) hj
      omega
  by_cases h : idx.size = 0
  · omega
  · have h1 := hge (idx.size - 1) (by omega)
    have h2 := hlt (idx.size - 1) (by omega)
    omega

/-- Stage 1's indices are no more numerous than the input bytes (from `IndexFactsStatement`). -/
theorem indices_size_le (hidx : SimdJson.Model.Stage2.IndexFactsStatement) (c : Call) :
    c.indices.size ≤ c.input.size :=
  size_le_of_increasing _ _ (hidx c.input).1 (hidx c.input).2

theorem ofNat_ne_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) (x : BitVec 64) :
    x + BitVec.ofNat 64 a ≠ x + BitVec.ofNat 64 b := by
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  omega

/-! ## Splitting two tape cells out of `LiveMemory` -/

/-- `LiveMemory` without tape cells `0` and `m`. -/
def LiveTapeRest (base : BitVec 64) (c : Call) (entry : State) (d : Data) (m : Nat) : SepProp :=
  TwoRest c.tape c.tapeCap m d.tape ∗ ReadOnlyMemory c ∗
    u32Buf c.idx (c.indices.size + 8) (idxFinal c) ∗ (c.strbuf ↦ₛ d.str) ∗ FrameMemory base entry d

theorem live_tape_split (base : BitVec 64) (c : Call) (entry : State) (d : Data) (m : Nat)
    (hm1 : 1 ≤ m) (hm : m < c.tapeCap) :
    LiveMemory base c entry d =
      ((c.tape + BitVec.ofNat 64 (8 * m)) ↦₆₄ d.tape m) ∗ (c.tape ↦₆₄ d.tape 0) ∗
        LiveTapeRest base c entry d m := by
  unfold LiveMemory LiveTapeRest
  rw [u64Buf_two_focus c.tape c.tapeCap m d.tape hm1 hm]
  ac_rfl

theorem live_tape_join (base : BitVec 64) (c : Call) (entry : State) (d : Data) (m : Nat)
    (hm1 : 1 ≤ m) (hm : m < c.tapeCap) (w0 wm : BitVec 64) :
    ((c.tape + BitVec.ofNat 64 (8 * m)) ↦₆₄ wm) ∗ (c.tape ↦₆₄ w0) ∗
        LiveTapeRest base c entry d m =
      LiveMemory base c entry { d with tape := u64Set (u64Set d.tape 0 w0) m wm } := by
  unfold LiveMemory LiveTapeRest
  rw [← u64Buf_two_unfocus c.tape c.tapeCap m d.tape w0 wm hm1 hm]
  show _ = ReadOnlyMemory c ∗ _ ∗ _ ∗ _ ∗ FrameMemory base entry d
  ac_rfl

/-! ## `doc_end` -/

theorem root_word_or (x : BitVec 64) (hx : x.toNat < 2 ^ 56) :
    (0x7200000000000000#64 ||| x) = 0x7200000000000000#64 + x := by
  have : x < 0x100000000000000#64 := by
    rw [BitVec.lt_def]; simpa using hx
  bv_decide

theorem doc_end_aligned (hidx : SimdJson.Model.Stage2.IndexFactsStatement) :
    AlignedHandlerStatement (fun _ ctl => ctl = .docEnd) := by
  intro base c entry ctl σ d s r halign hwf happ hinv hres _
  subst happ
  have hn := indices_size_le hidx c
  have hsz := hwf.size_lt_2GiB
  have hok := hinv.ok
  have hkle : σ.k ≤ c.indices.size := hok.k_le
  have hstep : step (inputOf c.input) .docEnd σ =
      if σ.k != c.indices.size || σ.ctrl then .fail
      else .done ((σ.tape.push (Tape.word Tape.tagRoot 0)).setIfInBounds 0
        (Tape.word Tape.tagRoot (σ.tape.size + 1))) σ.str := rfl
  rw [hstep] at hres
  by_cases hk : σ.k = c.indices.size
  · by_cases hc : σ.ctrl = true
    · -- a control character: `.Lfail` after the vector test
      simp only [hk, bne_self_eq_false, hc, Bool.or_true, ite_true] at hres
      rw [result_fail hres]
      have hctrl : ctrlWord (s.readVReg128 25#5) ≠ 0#64 := by
        intro h0
        rw [ctrl_test_zero] at h0
        obtain ⟨i, hi⟩ := hinv.v25.mp hc
        exact h0 i hi
      refine SepWP.seq (doc_end_front_ctrl base s _ _ hinv.pc hinv.running hinv.x2 ?_
        hinv.v24 hctrl) ?_
      · rw [hinv.x3, hk]
      intro sm Pm hpcm hrunm ⟨⟨msp, m18, mv⟩, hent⟩
      refine SepWP.weaken_pre hent ?_
      exact fail_exit base c entry d sm hpcm hrunm (msp.trans hinv.sp) halign (m18.trans hinv.x18)
        (fun i h1 h2 => (mv i h1 h2).trans (hinv.vregs i h1 h2)) hinv.sized
    · -- success
      have hc' : σ.ctrl = false := by simpa using hc
      simp only [hk, bne_self_eq_false, hc', Bool.or_false, Bool.false_eq_true, ite_false] at hres
      rw [result_done hres]
      have hctrl : ctrlWord (s.readVReg128 25#5) = 0#64 := by
        rw [ctrl_test_zero]
        intro i hi
        have := hinv.v25.mpr ⟨i, hi⟩
        rw [hc'] at this
        exact Bool.false_ne_true this
      have hm1 : 1 ≤ σ.tape.size := hok.tape_pos
      have hroom := hok.tape_room
      have hcap := hwf.tape_has_room
      simp only [pendingWords] at hroom
      have hm : σ.tape.size < c.tapeCap := by omega
      rw [live_tape_split base c entry d σ.tape.size hm1 hm]
      refine SepWP.seq (doc_end_front_ok base s _ _ _ _ _ _ hinv.pc hinv.running hinv.x2 ?_
        hinv.x4 hinv.x17 hinv.v24 hctrl) ?_
      · rw [hinv.x3, hk]
      intro sm Pm hpcm hrunm ⟨⟨⟨msp, m18, mv⟩, m0⟩, hent⟩
      refine SepWP.weaken_pre hent ?_
      rw [live_tape_join base c entry d σ.tape.size hm1 hm]
      refine epilogue_exit base c entry _ sm _ hpcm hrunm (msp.trans hinv.sp) halign
        (m18.trans hinv.x18) (fun i h1 h2 => (mv i h1 h2).trans (hinv.vregs i h1 h2))
        ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩ ?_
      have hmlt : σ.tape.size + 1 < 2 ^ 56 := by omega
      have hnw : (c.tape + BitVec.ofNat 64 (8 * σ.tape.size) - c.tape) >>> 3 + 1#64 =
          BitVec.ofNat 64 (σ.tape.size + 1) := by
        have e : c.tape + BitVec.ofNat 64 (8 * σ.tape.size) - c.tape =
            BitVec.ofNat 64 (8 * σ.tape.size) := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]
        rw [e]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
        omega
      rw [m0, hnw]
      unfold ExitOk
      refine ⟨?_, ?_, ?_⟩
      · simp only [Array.size_setIfInBounds, Array.size_push]
        rw [BitVec.toInt_eq_toNat_cond]; simp; omega
      · intro i hi
        simp only [Array.size_setIfInBounds, Array.size_push] at hi
        have hm0 : ¬ (0 = σ.tape.size) := by omega
        by_cases h1 : i = σ.tape.size
        · simp [h1, hm0, u64Set, Array.getElem_setIfInBounds, Array.getElem_push]
          rfl
        · by_cases h0 : i = 0
          · simp [h1, h0, hm0, u64Set, Array.getElem_setIfInBounds, Array.getElem_push]
            rw [root_word_or _ (by simp; omega)]
            simp only [Tape.word, UInt64.toBitVec_ofNat, BitVec.ofNat_add]
            apply BitVec.eq_of_toNat_eq
            simp [Tape.tagRoot, UInt64.toNat_ofNat, BitVec.toNat_add]
          · simp only [u64Set, h1, h0, if_false]
            rw [Array.getElem_setIfInBounds_ne (by simp; omega) (Ne.symm h0),
              Array.getElem_push_lt (by omega)]
            exact hinv.tape i (by omega) (by omega)
      · exact hinv.str
  · -- some index is left: `x2 ≠ x3`
    have hne : σ.k != c.indices.size := by simpa using hk
    simp only [hne, Bool.true_or, ite_true] at hres
    rw [result_fail hres]
    refine SepWP.seq (doc_end_front_short base s _ _ _ hinv.pc hinv.running hinv.x2 hinv.x3 ?_) ?_
    · exact ofNat_ne_of_lt (by omega) (by omega) (by omega) c.idx
    intro sm Pm hpcm hrunm ⟨⟨msp, m18, mv⟩, hent⟩
    refine SepWP.weaken_pre hent ?_
    exact fail_exit base c entry d sm hpcm hrunm (msp.trans hinv.sp) halign (m18.trans hinv.x18)
      (fun i h1 h2 => (mv i h1 h2).trans (hinv.vregs i h1 h2)) hinv.sized

/-! ## Loads from `LiveMemory` -/

theorem pack32_u32Bytes (n : Nat) (f : Nat → BitVec 32) (j : Nat) (hj : j < n) :
    pack32 ((u32Bytes n f).getD (4 * j) 0#8) ((u32Bytes n f).getD (4 * j + 1) 0#8)
      ((u32Bytes n f).getD (4 * j + 2) 0#8) ((u32Bytes n f).getD (4 * j + 3) 0#8) = f j := by
  rw [SimdJson.Proofs.FlattenAsm.u32Bytes_getD _ _ _ (by omega),
    SimdJson.Proofs.FlattenAsm.u32Bytes_getD _ _ _ (by omega),
    SimdJson.Proofs.FlattenAsm.u32Bytes_getD _ _ _ (by omega),
    SimdJson.Proofs.FlattenAsm.u32Bytes_getD _ _ _ (by omega)]
  have e0 : (4 * j) / 4 = j := by omega
  have e1 : (4 * j + 1) / 4 = j := by omega
  have e2 : (4 * j + 2) / 4 = j := by omega
  have e3 : (4 * j + 3) / 4 = j := by omega
  have m0 : (4 * j) % 4 = 0 := by omega
  have m1 : (4 * j + 1) % 4 = 1 := by omega
  have m2 : (4 * j + 2) % 4 = 2 := by omega
  have m3 : (4 * j + 3) % 4 = 3 := by omega
  rw [e0, e1, e2, e3, m0, m1, m2, m3]
  simp only [pack32]
  bv_decide

/-- Index entry `j` (one of Stage 1's or a sentinel). -/
theorem load_idx (base : BitVec 64) (c : Call) (entry : State) (d : Data) (j : Nat)
    (hj : j < c.indices.size + 8) :
    SepLoad32 (c.idx + BitVec.ofNat 64 (4 * j)) (LiveMemory base c entry d) (idxFinal c j) := by
  unfold LiveMemory
  refine SepLoad32.right (SepLoad32.left ?_)
  have h := SepLoad32.of_pointsToBytes (a := c.idx + BitVec.ofNat 64 (4 * j))
    (P := u32Buf c.idx (c.indices.size + 8) (idxFinal c) ∗ emp) (F := emp) (off := 4 * j) rfl
    (by simp; omega) rfl
  rw [pack32_u32Bytes _ _ _ hj] at h
  rw [sepConj_emp] at h
  exact h

/-- Input byte `p < len`. -/
theorem load_input (base : BitVec 64) (c : Call) (entry : State) (d : Data) (p : Nat)
    (hp : p < c.input.size) :
    SepLoad8 (c.buf + BitVec.ofNat 64 p) (LiveMemory base c entry d)
      (byte (inputOf c.input) p).toBitVec := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad8.left (SepLoad8.left ?_)
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  have h := SepLoad8.of_pointsToBytesRO (a := c.buf + BitVec.ofNat 64 p)
    (P := (c.buf ↦ᵣ (SimdJson.Proofs.Stage1Bridge.inputBytes c.input ++ c.padding)) ∗ emp) (F := emp)
    (off := p) rfl (by simp; omega) rfl
  rw [sepConj_emp] at h
  have hv : (SimdJson.Proofs.Stage1Bridge.inputBytes c.input ++ c.padding).getD p 0#8 =
      (byte (inputOf c.input) p).toBitVec := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    simp [SimdJson.Proofs.Stage1Bridge.inputBytes, byte, inputOf, hp]
  rw [hv] at h
  exact h

/-- Value class of byte `b` (table offset `b < 256`). -/
theorem load_class (base : BitVec 64) (c : Call) (entry : State) (d : Data) (b : Nat)
    (hb : b < 256) :
    SepLoad8 (c.tables + BitVec.ofNat 64 b) (LiveMemory base c entry d)
      (BitVec.ofNat 8 (Stage2Tables.valueClass b)) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad8.left (SepLoad8.right (SepLoad8.right (SepLoad8.right ?_)))
  have h := SepLoad8.of_pointsToBytesRO (a := c.tables + BitVec.ofNat 64 b)
    (P := (c.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec) ∗ emp) (F := emp)
    (off := b) rfl (by simp [Stage2Tables.tableBytes, Stage2Tables.size]; omega) rfl
  rw [sepConj_emp] at h
  have hv : (Stage2Tables.tableBytes.map UInt8.toBitVec).getD b 0#8 =
      BitVec.ofNat 8 (Stage2Tables.valueClass b) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, Stage2Tables.tableBytes, List.getElem?_map,
      List.getElem?_range (by simp [Stage2Tables.size]; omega)]
    simp [Stage2Tables.byteAt, hb]
    rfl
  rw [hv] at h
  exact h

/-- Array jump-table slot `cls < 9`: `[fp + 8 cls] = base + arrHandler cls`. -/
theorem load_arr_jump (base : BitVec 64) (c : Call) (entry : State) (d : Data) (cls : Nat)
    (hcls : cls < 9) :
    SepLoad64 (entry.sp - 432#64 + BitVec.ofNat 64 (8 * cls)) (LiveMemory base c entry d)
      (base + arrHandler cls) := by
  unfold LiveMemory FrameMemory
  refine SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right
    (SepLoad64.right (SepLoad64.left ?_)))))
  rw [u64Buf_focus _ 9 cls _ hcls]
  exact SepLoad64.of_eq rfl


/-! ## Step wrappers for the loads of `NEXT` / `DISPATCH_ARR` -/

/-- `ldr wt, [xn], #4`. -/
theorem step_ldr32_post4 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt rn : BitVec 5} {v : BitVec 32}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W32 .W32 false (.gpr rt) (.PostIndex (.gpr rn) 4#64)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad32 a P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      (((s.writeReg64 (.gpr rn) (a + 4#64)).writeReg64 (.gpr rt) (v.zeroExtend 64)).setPC (base + k'))
      P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr32 (ea := a) (wb := some (.gpr rn, a + 4#64)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

/-- `ldrb wt, [xn, xm]`. -/
theorem step_ldrb_reg {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a b : BitVec 64} {rt rn rm : BitVec 5} {v : BitVec 8}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W32 .B8 false (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)))
    (hrn : s.readReg64 (.gpr rn) = a) (hrm : s.readReg64 (.gpr rm) = b)
    (hload : SepLoad8 (a + b) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) (v.zeroExtend 64)).setPC (base + k'))
      P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr8 (ea := a + b) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn, hrm, extendVal]) hload ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

/-- `ldr xt, [sp, xm, lsl #3]` (the stack pointer must be 16-byte aligned). -/
theorem step_ldr64_sp_lsl3 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' fp b : BitVec 64} {rt rm : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W64 .X64 false (.gpr rt) (.RegOffset .sp (.gpr rm) .UXTX 3)))
    (hsp : s.sp = fp) (halign : fp &&& 0xf#64 = 0#64) (hrm : s.readReg64 (.gpr rm) = b)
    (hload : SepLoad64 (fp + (b <<< 3)) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) v).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr64 (ea := fp + (b <<< 3)) (wb := none) hpc hrun hfetch
    (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, State.spAligned, hsp, halign])
    (by simp [evalAddrMode, hsp, hrm, extendVal]) hload ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `br xn`. -/
theorem step_br {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k t : BitVec 64} {rn : BitVec 5}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.br (.gpr rn)))
    (hrn : s.readReg64 (.gpr rn) = t)
    (hnext : SepWP prog target_pc (s.setPC t) P post oom) :
    SepWP prog target_pc s P post oom := by
  refine SepWP.step_pure (s' := s.setPC t) hpc hrun hfetch ?_ rfl hnext
  subst hrn
  cases s
  rfl


/-! ## `NEXT` and `DISPATCH_ARR` -/

/-- What a stretch of code that writes only the registers in `ws` leaves unchanged. -/
def Keeps (ws : List Reg) (s s' : State) : Prop :=
  s'.status = .Running ∧ s'.sp = s.sp ∧
  (∀ r : Reg, r ∉ ws → s'.readReg64 r = s.readReg64 r) ∧
  (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i)

/-- **`NEXT`** (`ldr w9, [x2], #4; ldrb w10, [x0, x9]`) at `base + k`, reading index entry `j`
    (Stage 1's or a sentinel) and the input byte it points at. -/
theorem next_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (k : BitVec 64) (j : Nat)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 4#64)))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * j)) (hj : j < c.indices.size + 8)
    (hx0 : s.readReg64 .x0 = c.buf) (hp : (idxFinal c j).toNat < c.input.size)
    (hnext : ∀ s' : State, s'.pc = base + (k + 4#64 + 4#64) → Keeps [.x2, .x9, .x10] s s' →
      s'.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (j + 1)) →
      s'.readReg64 .x9 = BitVec.ofNat 64 (idxFinal c j).toNat →
      s'.readReg64 .x10 = (byte (inputOf c.input) (idxFinal c j).toNat).toBitVec.zeroExtend 64 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  refine step_ldr32_post4 hpc hrun hf0 hx2 (load_idx base c entry d j hj) rfl ?_
  have hx9 : BitVec.zeroExtend 64 (idxFinal c j) = BitVec.ofNat 64 (idxFinal c j).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  refine step_ldrb_reg (by simp) (by simp [hrun]) hf1 (by regs_simp [hx0]) (by regs_simp [hx9])
    (load_input base c entry d _ hp) rfl ?_
  have hx2' : c.idx + BitVec.ofNat 64 (4 * j) + 4#64 = c.idx + BitVec.ofNat 64 (4 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  refine hnext _ (by simp) ?_ (by regs_simp [hx2']) (by regs_simp [hx9]) (by regs_simp [])
  refine ⟨by simp [hrun], by simp, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨h2, h9, h10⟩ := hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h10,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ h9, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h2]
  · intro i; simp

theorem valueClass_lt (b : Nat) : Stage2Tables.valueClass b < 9 := by
  unfold Stage2Tables.valueClass
  iterate 8 (split; · omega)
  omega

/-- **`DISPATCH_ARR`** (`ldrb w11, [x7, x10]; ldr x12, [sp, x11, lsl #3]; br x12`) at `base + k`
    with `w10 = b`: jumps to `base + arrHandler (valueClass b)`. -/
theorem dispatch_arr_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (k : BitVec 64)
    (b : BitVec 8)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 7#5) (.gpr 10#5) .UXTX 0)))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.ldr .W64 .X64 false (.gpr 12#5) (.RegOffset .sp (.gpr 11#5) .UXTX 3)))
    (hf2 : (machineCode base).fetch (base + (k + 4#64 + 4#64)) = some (.br (.gpr 12#5)))
    (hx7 : s.readReg64 .x7 = c.tables) (hx10 : s.readReg64 .x10 = b.zeroExtend 64)
    (hsp : s.sp = entry.sp - 432#64) (halign : entry.sp &&& 0xf#64 = 0#64)
    (hnext : ∀ s' : State, s'.pc = base + arrHandler (Stage2Tables.valueClass b.toNat) →
      Keeps [.x11, .x12] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have hb : b.toNat < 256 := b.isLt
  have hcls := valueClass_lt b.toNat
  have hb64 : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  have hload := load_class base c entry d b.toNat hb
  rw [← hb64] at hload
  refine step_ldrb_reg hpc hrun hf0 hx7 hx10 hload rfl ?_
  have halign' : (entry.sp - 432#64) &&& 0xf#64 = 0#64 := by bv_decide
  have hc64 : (BitVec.ofNat 8 (Stage2Tables.valueClass b.toNat)).zeroExtend 64 =
      BitVec.ofNat 64 (Stage2Tables.valueClass b.toNat) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hjump := load_arr_jump base c entry d _ hcls
  have haddr : entry.sp - 432#64 + BitVec.ofNat 64 (8 * Stage2Tables.valueClass b.toNat) =
      entry.sp - 432#64 + (BitVec.ofNat 64 (Stage2Tables.valueClass b.toNat)) <<< 3 := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rw [haddr] at hjump
  refine step_ldr64_sp_lsl3 (by simp) (by simp [hrun]) hf1 (by simp [hsp]) halign'
    (by regs_simp [hc64]) hjump rfl ?_
  refine step_br (t := base + arrHandler (Stage2Tables.valueClass b.toNat)) (by simp)
    (by simp [hrun]) hf2 (by regs_simp []) ?_
  refine hnext _ (by simp) ⟨by simp [hrun], by simp, ?_, by intro i; simp⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h11, h12⟩ := hr
  simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h11,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ h12]

/-! ## `arr_cont` -/

/-- The index array does not wrap around the top of the address space. `Call.WellFormed` does not
    say this, but `cmp x2, x3; b.hi .Lfail` (array/object open, `.Lscope_end`) compares cursor
    addresses as unsigned numbers. -/
def IdxNoWrap (c : Call) : Prop := c.idx.toNat + 4 * (c.indices.size + 8) < 2 ^ 64

/-- `HandlerStatement` with the two facts the interface is missing: a 16-byte aligned entry `sp`
    and an index array that does not wrap. -/
def SafeHandlerStatement (applies : Input → Ctl → Prop) : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State) (ctl : Ctl) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)),
    entry.sp &&& 0xf#64 = 0#64 → IdxNoWrap c →
    c.WellFormed → applies (inputOf c.input) ctl →
    Inv base c entry ctl σ d s →
    Result (inputOf c.input) (step (inputOf c.input) ctl σ) r →
    Continues base c entry r (step (inputOf c.input) ctl σ) →
    Run base c entry r s (LiveMemory base c entry d)

theorem idxFinal_toNat (hidx : SimdJson.Model.Stage2.IndexFactsStatement) (c : Call)
    (hwf : c.WellFormed) (j : Nat) (hn : 0 < c.indices.size) :
    (idxFinal c j).toNat = c.indices.getD (if j < c.indices.size then j else 0) 0 := by
  have hlt := (hidx c.input).2
  have h : c.indices.getD (if j < c.indices.size then j else 0) 0 < c.input.size := by
    split
    · rename_i h
      exact hlt j h
    · exact hlt 0 hn
  have := hwf.size_lt_2GiB
  simp only [idxFinal, BitVec.toNat_ofNat]
  omega

/-- **Moving `Inv` to a new control point** when the step changed only `k`, `count` (and the
    registers `x2`, `x9..x15`, `x29`, flags): everything else carries over from `s`. -/
theorem inv_transfer {base : BitVec 64} {c : Call} {entry : State} {ctl ctl' : Ctl} {σ σ' : S}
    {d : Data} {s s' : State}
    (hinv : Inv base c entry ctl σ d s) (hok' : StateOk c (inputOf c.input) ctl' σ')
    (hpc' : s'.pc = ctlPC base (inputOf c.input) ctl') (hrun' : s'.status = .Running)
    (hsp' : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x29] →
      s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i)
    (hx2 : s'.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ'.k))
    (hx29 : s'.readReg64 .x29 = BitVec.ofNat 64 σ'.count)
    (hx9 : ∀ p, ctl' = .arrValue p ∨ ctl' = .objValue p →
      s'.readReg64 .x9 = BitVec.ofNat 64 p ∧
      s'.readReg64 .x10 = (byte (inputOf c.input) p).toBitVec.zeroExtend 64)
    (htape : σ'.tape = σ.tape) (hstr : σ'.str = σ.str) (hscope : σ'.scope = σ.scope)
    (hbs : σ'.bs = σ.bs) (hctrl : σ'.ctrl = σ.ctrl) :
    Inv base c entry ctl' σ' d s' := by
  have k : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x29] →
      s'.readReg64 r = s.readReg64 r := hregs
  refine
    { ok := hok', sized := hinv.sized, pc := hpc', running := hrun', sp := hsp'.trans hinv.sp,
      x18 := (k .x18 (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (hv i).trans (hinv.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hinv.x0, x1 := (k .x1 (by simp)).trans hinv.x1,
      x2 := hx2, x3 := (k .x3 (by simp)).trans hinv.x3,
      x4 := by rw [k .x4 (by simp), hinv.x4, htape],
      x5 := by rw [k .x5 (by simp), hinv.x5, hstr],
      x6 := (k .x6 (by simp)).trans hinv.x6, x7 := (k .x7 (by simp)).trans hinv.x7,
      x16 := by rw [k .x16 (by simp), hinv.x16, hscope],
      x17 := (k .x17 (by simp)).trans hinv.x17, x28 := (k .x28 (by simp)).trans hinv.x28,
      x8 := by rw [k .x8 (by simp), hbs]; exact hinv.x8,
      x29 := hx29,
      v25 := by rw [hv, hctrl]; exact hinv.v25,
      x9 := hx9,
      x19 := (k .x19 (by simp)).trans hinv.x19, x20 := (k .x20 (by simp)).trans hinv.x20,
      x21 := (k .x21 (by simp)).trans hinv.x21, x22 := (k .x22 (by simp)).trans hinv.x22,
      x23 := (k .x23 (by simp)).trans hinv.x23, x24 := (k .x24 (by simp)).trans hinv.x24,
      x25 := (k .x25 (by simp)).trans hinv.x25, x26 := (k .x26 (by simp)).trans hinv.x26,
      x27 := (k .x27 (by simp)).trans hinv.x27,
      v16 := (hv _).trans hinv.v16, v17 := (hv _).trans hinv.v17, v18 := (hv _).trans hinv.v18,
      v19 := (hv _).trans hinv.v19, v20 := (hv _).trans hinv.v20, v21 := (hv _).trans hinv.v21,
      v22 := (hv _).trans hinv.v22, v23 := (hv _).trans hinv.v23, v24 := (hv _).trans hinv.v24,
      tape := by rw [htape]; exact hinv.tape,
      str := by rw [hstr]; exact hinv.str }

theorem next_none {c : Call} {σ : S} (hk : ¬ σ.k < c.indices.size) :
    SimdJson.Model.Stage2.next (inputOf c.input) σ = none := by
  simp only [SimdJson.Model.Stage2.next]
  exact dif_neg hk

theorem next_some {c : Call} {σ : S} (hk : σ.k < c.indices.size) :
    SimdJson.Model.Stage2.next (inputOf c.input) σ =
      some (c.indices[σ.k], byte (inputOf c.input) c.indices[σ.k], { σ with k := σ.k + 1 }) := by
  simp only [SimdJson.Model.Stage2.next]
  exact dif_pos hk

theorem idx_getD_lt (hidx : SimdJson.Model.Stage2.IndexFactsStatement) (c : Call) {a b : Nat}
    (hab : a < b) (hb : b < c.indices.size) :
    (inputOf c.input).idx.getD a 0 < (inputOf c.input).idx.getD b 0 := by
  show c.indices.getD a 0 < c.indices.getD b 0
  simp only [Array.getD, dif_pos hb, dif_pos (Nat.lt_trans hab hb)]
  exact (hidx c.input).1 a b hab hb

theorem idx_getD_eq (c : Call) {a : Nat} (ha : a < c.indices.size) :
    (inputOf c.input).idx.getD a 0 = c.indices[a] := by
  show c.indices.getD a 0 = _
  simp only [Array.getD, dif_pos ha]; rfl

theorem arr_cont_safe (hidx : SimdJson.Model.Stage2.IndexFactsStatement) :
    SafeHandlerStatement (fun _ ctl => ctl = .arrCont) := by
  intro base c entry ctl σ d s r halign hnowrap hwf happ hinv hres hcont
  subst happ
  have hok := hinv.ok
  have hn := indices_size_le hidx c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hf0 := stage2_fetch base stage2_decode_0x9f0
  have hf1 := stage2_fetch base stage2_decode_0x9f4
  have hf2 := stage2_fetch base stage2_decode_0x9f8
  have hf3 := stage2_fetch base stage2_decode_0x9fc
  have hf4 := stage2_fetch base stage2_decode_0xa00
  have hf5 := stage2_fetch base stage2_decode_0xa04
  have hf6 := stage2_fetch base stage2_decode_0xa08
  have hf7 := stage2_fetch base stage2_decode_0xa0c
  have hf8 := stage2_fetch base stage2_decode_0xa10
  have hf9 := stage2_fetch base stage2_decode_0xa14
  have hf10 := stage2_fetch base stage2_decode_0xa18
  have hf11 := stage2_fetch base stage2_decode_0xa1c
  have hf12 := stage2_fetch base stage2_decode_0xa20
  have hf13 := stage2_fetch base stage2_decode_0xa24
  have hp : (idxFinal c σ.k).toNat < c.input.size := by
    rw [idxFinal_toNat hidx c hwf σ.k hn0]
    have hlt := (hidx c.input).2
    split
    · rename_i h
      exact hlt _ h
    · exact hlt 0 hn0
  unfold Run
  refine next_spec base c entry d s 0x9f0#64 σ.k hinv.pc hinv.running hf0 hf1 hinv.x2 (by omega)
    hinv.x0 hp ?_
  intro s1 hpc1 hkeep1 h2 h9 h10
  obtain ⟨hrun1, hsp1, hr1, hv1⟩ := hkeep1
  simp only [BitVec.reduceAdd] at hpc1
  have hx18 : s1.readReg64 .x18 = entry.readReg64 .x18 := (hr1 .x18 (by simp)).trans hinv.x18
  -- the byte is neither `,` nor `]`: `.Larr_not_comma` → `.Lfail`
  have fail_tail : ∀ w : BitVec 8, s1.readReg64 .x10 = w.zeroExtend 64 → w ≠ 44#8 → w ≠ 93#8 →
      SepWP (machineCode base) (returnAddress entry) s1 (LiveMemory base c entry d)
        (FinalPost c entry none) := by
    intro w hw10 hw1 hw2
    clear h10 h9 h2
    sym_block
    wp_step
    have hc1 : (BitVec.zeroExtend 32 w != 44#32) = true := by simp; bv_decide
    rw [if_pos hc1]
    sym_block
    wp_step
    have hc2 : (BitVec.zeroExtend 32 w != 93#32) = true := by simp; bv_decide
    rw [if_pos hc2]
    exact fail_exit base c entry d _ (by simp) (by simp [hrun1]) (by simp [hsp1, hinv.sp]) halign
      (by simp [hx18]) (fun i h1 h2 => by simp [hv1, hinv.vregs i h1 h2]) hinv.sized
  by_cases hlt : σ.k < c.indices.size
  · have hpk : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
      rw [idxFinal_toNat hidx c hwf σ.k hn0]
      simp only [hlt, ite_true, Array.getD, dif_pos hlt]
      rfl
    rw [hpk] at h10 h9
    have hstep : step (inputOf c.input) .arrCont σ =
        (if byte (inputOf c.input) c.indices[σ.k] == 0x2c then
          match SimdJson.Model.Stage2.next (inputOf c.input)
              { σ with k := σ.k + 1, count := σ.count + 1 } with
          | none => .fail
          | some (p, _, s) => .next (.arrValue p) s
        else if byte (inputOf c.input) c.indices[σ.k] == 0x5d then
          .next .arrClose { σ with k := σ.k + 1 }
        else .fail) := by
      simp only [step, next_some hlt]
      rfl
    rw [hstep] at hres hcont
    by_cases hb1 : byte (inputOf c.input) c.indices[σ.k] = 0x2c
    · -- `,`: the next element
      simp only [hb1, beq_self_eq_true, ite_true] at hres hcont
      rw [hb1] at h10
      sym_block
      have hj1 : σ.k + 1 < c.indices.size + 8 := by omega
      have hp1 : (idxFinal c (σ.k + 1)).toNat < c.input.size := by
        rw [idxFinal_toNat hidx c hwf _ hn0]
        have hlt' := (hidx c.input).2
        split
        · rename_i h; exact hlt' _ h
        · exact hlt' 0 hn0
      refine next_spec base c entry d _ 0xa04#64 (σ.k + 1) (by simp) (by simp [hrun1]) hf5 hf6
        (by simp [h2]) hj1 (by simp; rw [hr1 .x0 (by simp)]; exact hinv.x0) hp1 ?_
      intro s3 hpc3 hkeep3 h2' h9' h10'
      obtain ⟨hrun3, hsp3, hr3, hv3⟩ := hkeep3
      simp only [BitVec.reduceAdd] at hpc3
      -- registers of `s3` that come from `s` (all but `x2, x9, x10, x29` and the flags)
      have hk3 : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10, .x29] → s3.readReg64 r = s.readReg64 r := by
        intro r hr
        have hr' : r ∉ [Reg.x2, .x9, .x10] := by
          intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
          rcases h with h | h | h <;> simp [h]
        have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
        rw [hr3 r hr']
        simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
          Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h29]
        exact hr1 r hr'
      have hx29 : s3.readReg64 .x29 = BitVec.ofNat 64 (σ.count + 1) := by
        rw [hr3 .x29 (by simp)]
        simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
          Arm64.State.readReg64_setPState]
        regs_simp [hr1 .x29 (by simp), hinv.x29]
        apply BitVec.eq_of_toNat_eq; simp
      by_cases hlt2 : σ.k + 1 < c.indices.size
      · -- another element: dispatch on its first byte
        have hpk1 : (idxFinal c (σ.k + 1)).toNat = c.indices[σ.k + 1] := by
          rw [idxFinal_toNat hidx c hwf _ hn0]
          simp only [hlt2, ite_true, Array.getD, dif_pos hlt2]
          rfl
        rw [hpk1] at h9' h10'
        have hnext2 : SimdJson.Model.Stage2.next (inputOf c.input)
            { σ with k := σ.k + 1, count := σ.count + 1 } =
            some (c.indices[σ.k + 1], byte (inputOf c.input) c.indices[σ.k + 1],
              { σ with k := σ.k + 1 + 1, count := σ.count + 1 }) := next_some (σ := { σ with k := σ.k + 1, count := σ.count + 1 }) hlt2
        rw [hnext2] at hcont
        refine dispatch_arr_spec base c entry d s3 0xa0c#64 _ hpc3 hrun3 hf7 hf8 hf9
          (by rw [hk3 .x7 (by simp)]; exact hinv.x7) h10' (by rw [hsp3]; simp [hsp1, hinv.sp])
          halign ?_
        intro s4 hpc4 hkeep4
        obtain ⟨hrun4, hsp4, hr4, hv4⟩ := hkeep4
        have hok' : StateOk c (inputOf c.input) (.arrValue c.indices[σ.k + 1])
            { σ with k := σ.k + 1 + 1, count := σ.count + 1 } := by
          have hroom := hok.tape_room
          have hstr := hok.str_room
          simp only [pendingWords, pendingStrBytes] at hroom hstr
          have hm1 := idx_getD_lt hidx c (a := σ.k - 1) (b := σ.k) (by omega) hlt
          have hm2 := idx_getD_lt hidx c (a := σ.k) (b := σ.k + 1) (by omega) hlt2
          refine ⟨by simp, by show σ.k + 1 + 1 ≤ c.indices.size; omega,
            by simp [pendingWords]; omega, hok.tape_pos, hok.scope_lt,
            by simp; have := hok.count_le; omega, ?_, hok.bs_le,
            fun _ => hok.root_open (by simp)⟩
          simp only [pendingStrBytes, Nat.add_sub_cancel]
          omega
        refine hcont _ _ d _ (Reach.here _ _) ?_
        refine inv_transfer hinv hok' ?_ hrun4 (by rw [hsp4, hsp3]; simp [hsp1]) ?_
          (fun i => by rw [hv4, hv3]; simp [hv1]) (by rw [hr4 .x2 (by simp), h2']) 
          (by rw [hr4 .x29 (by simp), hx29]) ?_ rfl rfl rfl rfl rfl
        · rw [hpc4]; simp [ctlPC, classAt]
        · intro r hr
          have hr' : r ∉ [Reg.x2, .x9, .x10, .x29] := by
            intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | h | h | h <;> simp [h]
          have hr'' : r ∉ [Reg.x11, .x12] := by
            intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | h <;> simp [h]
          rw [hr4 r hr'', hk3 r hr']
        · intro p hp
          simp only [Ctl.arrValue.injEq, reduceCtorEq, or_false] at hp
          subst hp
          exact ⟨by rw [hr4 .x9 (by simp), h9'], by rw [hr4 .x10 (by simp), h10']⟩
      · -- the indices are exhausted: the sentinel is `[` or `{`, and the open rejects it
        have hkn1 : σ.k + 1 = c.indices.size := by omega
        have hnext2 : SimdJson.Model.Stage2.next (inputOf c.input)
            { σ with k := σ.k + 1, count := σ.count + 1 } = none :=
          next_none (σ := { σ with k := σ.k + 1, count := σ.count + 1 }) hlt2
        rw [hnext2] at hres
        rw [result_fail hres]
        have hpk1 : (idxFinal c (σ.k + 1)).toNat = c.indices[0] := by
          rw [idxFinal_toNat hidx c hwf _ hn0]
          simp only [hlt2, ite_false, Array.getD, dif_pos hn0]
          rfl
        rw [hpk1] at h10'
        have hroot := hok.root_open (by simp)
        rw [idx_getD_eq c hn0] at hroot
        have hx2' : s3.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (c.indices.size + 1)) := by
          rw [h2', hkn1]
        have hx3' : s3.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size) := by
          rw [hk3 .x3 (by simp)]; exact hinv.x3
        have hhi : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
            (c.idx + BitVec.ofNat 64 (4 * (c.indices.size + 1))) = true := by
          have := hnowrap
          unfold IdxNoWrap at this
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        refine dispatch_arr_spec base c entry d s3 0xa0c#64 _ hpc3 hrun3 hf7 hf8 hf9
          (by rw [hk3 .x7 (by simp)]; exact hinv.x7) h10' (by rw [hsp3]; simp [hsp1, hinv.sp])
          halign ?_
        intro s4 hpc4 hkeep4
        obtain ⟨hrun4, hsp4, hr4, hv4⟩ := hkeep4
        have h42 : s4.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (c.indices.size + 1)) := by
          rw [hr4 .x2 (by simp), hx2']
        have h43 : s4.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size) := by
          rw [hr4 .x3 (by simp), hx3']
        clear h10 h9 h2 h10' h9' h2' hx2' hx3'
        rcases hroot with hb0 | hb0
        · have hf0' := stage2_fetch base stage2_decode_0x160
          have hf1' := stage2_fetch base stage2_decode_0x164
          rw [hb0] at hpc4
          simp [arrHandler, Stage2Tables.valueClass] at hpc4
          sym_block
          exact fail_exit base c entry d _ (by simp) (by simp [hrun4]) (by simp [hsp4, hsp3, hsp1, hinv.sp])
            halign (by simp; rw [hr4 .x18 (by simp), hk3 .x18 (by simp)]; exact hinv.x18)
            (fun i h1 h2 => by simp [hv4, hv3, hv1, hinv.vregs i h1 h2]) hinv.sized
        · have hf0' := stage2_fetch base stage2_decode_0xa90
          have hf1' := stage2_fetch base stage2_decode_0xa94
          rw [hb0] at hpc4
          simp [arrHandler, Stage2Tables.valueClass] at hpc4
          sym_block
          exact fail_exit base c entry d _ (by simp) (by simp [hrun4]) (by simp [hsp4, hsp3, hsp1, hinv.sp])
            halign (by simp; rw [hr4 .x18 (by simp), hk3 .x18 (by simp)]; exact hinv.x18)
            (fun i h1 h2 => by simp [hv4, hv3, hv1, hinv.vregs i h1 h2]) hinv.sized
    · by_cases hb2 : byte (inputOf c.input) c.indices[σ.k] = 0x5d
      · -- `]`: close the array
        simp only [hb1, hb2, beq_self_eq_true, ite_true, ite_false, beq_iff_eq] at hres hcont
        rw [if_neg (by decide)] at hcont
        rw [hb2] at h10
        sym_block
        have hok' : StateOk c (inputOf c.input) .arrClose { σ with k := σ.k + 1 } := by
          have hroom := hok.tape_room
          have hstr := hok.str_room
          simp only [pendingWords, pendingStrBytes] at hroom hstr
          have hmono := idx_getD_lt hidx c (a := σ.k - 1) (b := σ.k) (by omega) hlt
          refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
            by simp [pendingWords]; omega, hok.tape_pos,
            hok.scope_lt, by simp; have := hok.count_le; omega, ?_, hok.bs_le,
            fun _ => hok.root_open (by simp)⟩
          simp only [pendingStrBytes, Nat.add_sub_cancel]
          omega
        refine hcont .arrClose { σ with k := σ.k + 1 } d _ (Reach.here _ _) ?_
        refine inv_transfer hinv hok' (by simp [ctlPC]) (by simp [hrun1]) (by simp [hsp1]) ?_
          (fun i => by simp [hv1]) ?_ ?_ (fun p hp => by simp at hp) rfl rfl rfl rfl rfl
        · intro r hr
          have hr' : r ∉ [Reg.x2, .x9, .x10] := by
            intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
            rcases h with h | h | h <;> simp [h]
          simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
            Arm64.State.readReg64_setPState]
          exact hr1 r hr'
        · simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
            Arm64.State.readReg64_setPState, h2]
        · simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
            Arm64.State.readReg64_setPState]
          rw [hr1 .x29 (by simp), hinv.x29]
      · simp only [hb1, hb2, beq_iff_eq, ite_false] at hres
        rw [result_fail hres]
        refine fail_tail _ h10 ?_ ?_
        · intro h; apply hb1; exact UInt8.toBitVec_inj.mp h
        · intro h; apply hb2; exact UInt8.toBitVec_inj.mp h
  · -- the indices are exhausted: the sentinel's byte is `[` or `{`
    have hkn' : σ.k = c.indices.size := by omega
    have hpk : (idxFinal c σ.k).toNat = c.indices[0] := by
      rw [idxFinal_toNat hidx c hwf σ.k hn0]
      simp only [hlt, ite_false, Array.getD, dif_pos hn0]
      rfl
    have hstep : step (inputOf c.input) .arrCont σ = .fail := by
      simp only [step, next_none hlt]
    rw [hstep] at hres
    rw [result_fail hres]
    rw [hpk] at h10
    have hroot := hok.root_open (by simp)
    have h0 : (inputOf c.input).idx.getD 0 0 = c.indices[0] := by
      show c.indices.getD 0 0 = _
      simp only [Array.getD, dif_pos hn0]; rfl
    rw [h0] at hroot
    refine fail_tail _ h10 ?_ ?_
    · rcases hroot with h | h <;> rw [h] <;> decide
    · rcases hroot with h | h <;> rw [h] <;> decide

end SimdJson.Stage2
