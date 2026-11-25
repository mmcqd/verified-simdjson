import SimdJson.Model.Stage2
import SimdJson.Proofs.Stage2Statement
import SimdJson.Generated.Stage2Labels

/-!
# Stage 2: the interface between the model and the machine code

`Stage2CorrectStatement` (`Stage2Statement.lean`) is proved in two halves that meet at the
executable model `SimdJson.Model.Stage2`:

* pure: `ModelCorrectStatement`, `RunResultStatement`, `IndexFactsStatement` (in the model file);
* machine code: the statements in this file.

This file fixes the vocabulary of the machine-code half so that its pieces can be proved
independently and then fit together without adapters:

* `Data`, `FrameMemory`, `LiveMemory` — the memory the kernel owns between the prologue and
  the epilogue, with the contents that are not determined by the model as explicit parameters;
* `ctlPC` — the code address of each control point of the model;
* `Inv` — when a machine state *is at* control point `c` in model state `σ`;
* `FinalPost`, `Run` — "from here the function returns what the model's result `r` says";
* `HandlerStatement` — the one shape every handler theorem has, in continuation-passing form:
  *if every later control point of the model run finishes correctly, so does this one*;
* `StartStatement` — the same for the prologue up to the first dispatch;
* `Stage2RefinesStatement` — what the pieces add up to.

Why continuation-passing: the kernel is threaded code. A handler does not return to a loop
head; it jumps to whichever handler comes next, and how far it gets before the next dispatch
depends on the path it took (a number followed by `,` goes straight to the next element's
handler, the same number parsed by the generic routine goes through `.Larray_continue`). A
statement of the form "from label A the code reaches label B" would have to encode those paths.
`HandlerStatement` does not: the prover runs the code to whatever dispatch it reaches, shows
`Inv` there for the model state some steps later (`Reach`), and applies the hypothesis.

Nothing here is trusted: these are intermediate definitions, and a mistake in them shows up as a
statement that cannot be proved (report it; do not patch around it).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Proofs.FlattenAsm (u32Buf)
open SimdJson.Proofs.NeonSteps (lane8 splat8)

/-! ## Code addresses -/

/-- Offset of the handler the array jump table (`[sp + 8 * class]`) holds for a value class. -/
def arrHandler (cls : Nat) : BitVec 64 :=
  if cls = 1 ∨ cls = 8 then Stage2Labels.a_num
  else if cls = 2 then Stage2Labels.a_str
  else if cls = 3 then Stage2Labels.a_true
  else if cls = 4 then Stage2Labels.a_false
  else if cls = 5 then Stage2Labels.a_null
  else if cls = 6 then Stage2Labels.a_lb
  else if cls = 7 then Stage2Labels.a_lc
  else Stage2Labels.fail

/-- Offset of the handler the object jump table (`[sp + 128 + 8 * class]`) holds. -/
def objHandler (cls : Nat) : BitVec 64 :=
  if cls = 1 ∨ cls = 8 then Stage2Labels.o_num
  else if cls = 2 then Stage2Labels.o_str
  else if cls = 3 then Stage2Labels.o_true
  else if cls = 4 then Stage2Labels.o_false
  else if cls = 5 then Stage2Labels.o_null
  else if cls = 6 then Stage2Labels.o_lb
  else if cls = 7 then Stage2Labels.o_lc
  else Stage2Labels.fail

/-- Value class of the input byte at `p`. -/
def classAt (inp : Input) (p : Nat) : Nat := Stage2Tables.valueClass (byte inp p).toNat

/-- The code address of a control point: the handler a value dispatches to, or the label. -/
def ctlPC (base : BitVec 64) (inp : Input) : Ctl → BitVec 64
  | .arrValue p => base + arrHandler (classAt inp p)
  | .objValue p => base + objHandler (classAt inp p)
  | .arrCont => base + Stage2Labels.array_continue
  | .objCont => base + Stage2Labels.object_continue
  | .arrClose => base + Stage2Labels.arr_close
  | .objClose => base + Stage2Labels.obj_close
  | .docEnd => base + Stage2Labels.document_end

/-! ## Memory between prologue and epilogue -/

/-- The index array after the prologue: Stage 1's `n` indices, then 8 sentinels equal to the
    first index. -/
def idxFinal (c : Call) : Nat → BitVec 32 :=
  fun j => BitVec.ofNat 32 (c.indices.getD (if j < c.indices.size then j else 0) 0)

/-- The memory contents the model does not determine. -/
structure Data where
  /-- The tape words (the model fixes words `1 .. tape.size - 1`). -/
  tape : Nat → BitVec 64
  /-- The string buffer (the model fixes a prefix). -/
  str : List (BitVec 8)
  /-- The 2,048 bytes below the frame (scratch for the exact decimal-to-double fallback). -/
  low : List (BitVec 8)
  /-- The unused jump-table slots `[sp + 72, sp + 128)` and `[sp + 200, sp + 256)`. -/
  gapA : List (BitVec 8)
  gapB : List (BitVec 8)
  /-- The two spill words at `[sp + 352, sp + 368)`. -/
  spill : Nat → BitVec 64

/-- Sizes of the `Data` pieces. -/
structure Data.WellSized (c : Call) (d : Data) : Prop where
  str : d.str.length = c.strbufCap
  low : d.low.length = 2048
  gapA : d.gapA.length = 56
  gapB : d.gapB.length = 56

/-- The entry values of `x19 .. x30`, in the order of their save slots `[sp + 256 + 8 i]`. -/
def savedReg (entry : State) (i : Nat) : BitVec 64 :=
  entry.readReg64
    ([Reg.x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30].getD i .x30)

/-- The function's 2,480 bytes of stack while it runs (`fp = entry sp - 432` is its `sp`):

    | address                 | contents                                              |
    |-------------------------|-------------------------------------------------------|
    | `[fp - 2048, fp)`       | scratch (`low`)                                       |
    | `[fp, fp + 72)`         | array jump table: `base + arrHandler cls`, `cls < 9`  |
    | `[fp + 72, fp + 128)`   | unused (`gapA`)                                       |
    | `[fp + 128, fp + 200)`  | object jump table: `base + objHandler cls`            |
    | `[fp + 200, fp + 256)`  | unused (`gapB`)                                       |
    | `[fp + 256, fp + 352)`  | saved `x19 .. x30`                                    |
    | `[fp + 352, fp + 368)`  | spill                                                 |
    | `[fp + 368, fp + 432)`  | 32 bytes `0x00`, then 32 bytes `0x20`                 | -/
def FrameMemory (base : BitVec 64) (entry : State) (d : Data) : SepProp :=
  let fp := entry.sp - 432#64
  ((fp - 2048#64) ↦ₛ d.low) ∗
  u64Buf fp 9 (fun cls => base + arrHandler cls) ∗
  ((fp + 72#64) ↦ₛ d.gapA) ∗
  u64Buf (fp + 128#64) 9 (fun cls => base + objHandler cls) ∗
  ((fp + 200#64) ↦ₛ d.gapB) ∗
  u64Buf (fp + 256#64) 12 (savedReg entry) ∗
  u64Buf (fp + 352#64) 2 d.spill ∗
  ((fp + 368#64) ↦ₛ (List.replicate 32 0x00#8 ++ List.replicate 32 0x20#8))

/-- Everything the function owns between prologue and epilogue. -/
def LiveMemory (base : BitVec 64) (c : Call) (entry : State) (d : Data) : SepProp :=
  ReadOnlyMemory c ∗
  u32Buf c.idx (c.indices.size + 8) (idxFinal c) ∗
  u64Buf c.tape c.tapeCap d.tape ∗
  (c.strbuf ↦ₛ d.str) ∗
  FrameMemory base entry d

/-! ## The invariant -/

/-- The 16 table bytes at offset `off`, as a NEON register value (byte `i` in lane `i`). -/
def tableVec (off : Nat) : BitVec 128 :=
  BitVec.ofNat 128 ((List.range 16).foldr (fun i acc => Stage2Tables.byteAt (off + i) + 256 * acc) 0)

/-- Tape words the control point is about to write before it next reads an index: a value may
    write two (a number), a close writes one. -/
def pendingWords : Ctl → Nat
  | .arrValue _ => 2
  | .objValue _ => 2
  | .arrClose => 1
  | .objClose => 1
  | _ => 0

/-- The three fields of a back-link slot word (written by `openScope`, read by `closeScope`):
    the parent's count saturated at `0xffffff`, the distance in words to the parent's slot, and
    the parent's context (`0` root, `1` array, `2` object). -/
def linkCount (w : UInt64) : Nat := w.toNat / 2 ^ 40
def linkDist (w : UInt64) : Nat := w.toNat / 8 % 2 ^ 37
def linkCtx (w : UInt64) : Nat := w.toNat % 8

/-- **The open containers form a well-formed chain** through their back-link slots: slot `s`
    (the innermost open container) is a real tape slot; its saved count is at most the number of
    indices consumed; and either it is the root container (context `0`; closing it ends the
    document) or its context is array/object and its distance leads to another slot of the
    chain, strictly below it and at or above slot `1`. A close reads exactly these fields. -/
inductive ScopeChain (tape : Array UInt64) (k : Nat) : Nat → Prop
  | root {s : Nat} (hs : 1 ≤ s) (hlt : s < tape.size)
      (hctx : linkCtx (tape.getD s 0) = 0)
      (hcnt : linkCount (tape.getD s 0) ≤ k)
      (hdist : linkDist (tape.getD s 0) ≤ s) : ScopeChain tape k s
  | inner {s : Nat} (hlt : s < tape.size)
      (hctx : linkCtx (tape.getD s 0) = 1 ∨ linkCtx (tape.getD s 0) = 2)
      (hcnt : linkCount (tape.getD s 0) ≤ k)
      (hdist : 1 ≤ linkDist (tape.getD s 0))
      (hbelow : linkDist (tape.getD s 0) < s)
      (parent : ScopeChain tape k (s - linkDist (tape.getD s 0))) : ScopeChain tape k s

/-- String-buffer slack reserved at a control point (see `StateOk.str_room`). -/
def pendingStrBytes : Ctl → Nat
  | .arrValue _ => 3
  | .objValue _ => 3
  | _ => 0

/-- Facts about the model state that the kernel's memory safety rests on. -/
structure StateOk (c : Call) (inp : Input) (ctl : Ctl) (σ : S) : Prop where
  /-- At least one index has been consumed, and no more than there are. -/
  k_pos : 1 ≤ σ.k
  k_le : σ.k ≤ inp.idx.size
  /-- The tape has room: two words per consumed index, plus the root word. -/
  tape_room : σ.tape.size + pendingWords ctl ≤ 2 * σ.k + 1
  tape_pos : 1 ≤ σ.tape.size
  scope_lt : σ.scope < σ.tape.size
  count_le : σ.count ≤ σ.k
  /-- The string buffer holds at most three bytes per input byte up to and including the last
      index read (an empty string costs five bytes for its two quotes); at a value, which may be
      a string about to be copied, not counting that index. -/
  str_room : σ.str.size + pendingStrBytes ctl ≤ 3 * (inp.idx.getD (σ.k - 1) 0 + 1)
  bs_le : σ.bs ≤ inp.bytes.size
  /-- The backslash cursor is the first backslash not yet consumed: there is none from the last
      index read up to it. -/
  bs_first : ∀ i, inp.idx.getD (σ.k - 1) 0 ≤ i → i < σ.bs → byte inp i ≠ 0x5c
  /-- At a value, its position is the index entry just read. -/
  value_at : ∀ p, ctl = .arrValue p ∨ ctl = .objValue p → inp.idx.getD (σ.k - 1) 0 = p
  /-- Inside a container, the open containers' back-links are consistent. -/
  chain : ctl ≠ .docEnd → ScopeChain σ.tape σ.k σ.scope
  /-- Inside a container the document starts with `[` or `{` (so the sentinels read as one). -/
  root_open : ctl ≠ .docEnd → byte inp (inp.idx.getD 0 0) = 0x5b ∨ byte inp (inp.idx.getD 0 0) = 0x7b

/-- **The machine state `s` is at control point `ctl` in model state `σ`**, for the call `c`
    entered in state `entry` with the code at `base` and memory contents `d`. -/
structure Inv (base : BitVec 64) (c : Call) (entry : State) (ctl : Ctl) (σ : S) (d : Data)
    (s : State) : Prop where
  ok : StateOk c (inputOf c.input) ctl σ
  sized : d.WellSized c
  pc : s.pc = ctlPC base (inputOf c.input) ctl
  running : s.status = .Running
  sp : s.sp = entry.sp - 432#64
  /-- The entry stack pointer is 16-byte aligned (`AtEntry.sp_aligned`), hence so is `sp`; the
      ISA model faults on a misaligned `sp`-relative access. -/
  sp_aligned : entry.sp &&& 0xf#64 = 0#64
  x18 : s.readReg64 .x18 = entry.readReg64 .x18
  /-- `v8 .. v15` are never written. -/
  vregs : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → s.readVReg128 i = entry.readVReg128 i
  -- pointers
  x0 : s.readReg64 .x0 = c.buf
  x1 : s.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size
  x2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ.k)
  x3 : s.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size)
  x4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size)
  x5 : s.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 σ.str.size
  x6 : s.readReg64 .x6 = c.bitmap
  x7 : s.readReg64 .x7 = c.tables
  x16 : s.readReg64 .x16 = c.tape + BitVec.ofNat 64 (8 * σ.scope)
  x17 : s.readReg64 .x17 = c.tape
  x28 : s.readReg64 .x28 = c.strbuf
  -- state
  /-- `x8`: the next unconsumed backslash; when there is none the kernel holds some value at or
      past the end of the input. -/
  x8 : (σ.bs < c.input.size ∧ (s.readReg64 .x8).toNat = σ.bs) ∨
       (σ.bs = c.input.size ∧ c.input.size ≤ (s.readReg64 .x8).toNat)
  x29 : s.readReg64 .x29 = BitVec.ofNat 64 σ.count
  /-- `v25`: running minimum of copied string bytes. -/
  v25 : σ.ctrl = true ↔ ∃ i : Fin 16, (lane8 (s.readVReg128 25#5) i).toNat < 0x20
  /-- At a value, `w9` is its position and `w10` its first byte. -/
  x9 : ∀ p, ctl = .arrValue p ∨ ctl = .objValue p →
    s.readReg64 .x9 = BitVec.ofNat 64 p ∧
    s.readReg64 .x10 = (byte (inputOf c.input) p).toBitVec.zeroExtend 64
  -- constants
  x19 : s.readReg64 .x19 = 0x2200000000000000#64
  x20 : s.readReg64 .x20 = 0x6c00000000000000#64
  x21 : s.readReg64 .x21 = 100000000#64
  x22 : s.readReg64 .x22 = 10000000000000000#64
  x23 : s.readReg64 .x23 = 0x00000001000a0064#64
  x24 : s.readReg64 .x24 = entry.sp - 432#64 + 128#64
  x25 : s.readReg64 .x25 = c.tables + 256#64
  x26 : s.readReg64 .x26 = 0x6400000000000000#64
  x27 : s.readReg64 .x27 = c.tables + 1952#64
  v16 : s.readVReg128 16#5 = splat8 0x30#8
  v17 : s.readVReg128 17#5 = splat8 10#8
  v18 : s.readVReg128 18#5 = tableVec 13136
  v19 : s.readVReg128 19#5 = tableVec 13152
  v20 : s.readVReg128 20#5 = tableVec 13168
  v21 : s.readVReg128 21#5 = tableVec 13184
  v22 : s.readVReg128 22#5 = tableVec 13200
  v23 : s.readVReg128 23#5 = tableVec 13216
  v24 : s.readVReg128 24#5 = splat8 0x1f#8
  -- memory contents fixed by the model
  tape : ∀ i (h : i < σ.tape.size), 1 ≤ i → d.tape i = (σ.tape[i]).toBitVec
  str : ∀ i (h : i < σ.str.size), d.str[i]? = some (σ.str[i]).toBitVec

/-! ## Finishing -/

/-- What the function must have done when it returns, if the model's result is `r`: the memory is
    handed back; for `some (tape, str)` it returns `tape.size` and the tape and string buffer
    start with `tape` and `str`; for `none` it returns `-1`; the indices are intact and the
    callee-saved registers restored. -/
def FinalPost (c : Call) (entry : State) (r : Option (Array UInt64 × Array UInt8)) :
    State → SepProp → Prop :=
  fun final memory =>
    ∃ (idxData' : Nat → BitVec 32) (tapeData' : Nat → BitVec 64)
      (strData' stackData' : List (BitVec 8)),
      (memory ⊢ ReadOnlyMemory c ∗
        WritableMemory c entry.sp idxData' tapeData' strData' stackData') ∧
      strData'.length = c.strbufCap ∧ stackData'.length = stackBytes ∧
      (match r with
        | some (tape, str) =>
          returnValue final = (tape.size : Int) ∧
          (∀ i (h : i < tape.size), tapeData' i = (tape[i]).toBitVec) ∧
          (∀ i (h : i < str.size), strData'[i]? = some (str[i]).toBitVec)
        | none => returnValue final = -1) ∧
      HoldsIndices idxData' c.indices ∧
      RegistersRestored entry final

/-- From machine state `s` owning `P`, the function returns to its caller having done what the
    model's result `r` says. -/
def Run (base : BitVec 64) (c : Call) (entry : State)
    (r : Option (Array UInt64 × Array UInt8)) (s : State) (P : SepProp) : Prop :=
  SepWP (machineCode base) (returnAddress entry) s P (FinalPost c entry r)

/-- The hypothesis every handler theorem may use: every control point the model reaches from
    outcome `o` finishes correctly. -/
def Continues (base : BitVec 64) (c : Call) (entry : State)
    (r : Option (Array UInt64 × Array UInt8)) (o : Outcome) : Prop :=
  ∀ (ctl' : Ctl) (σ' : S) (d' : Data) (s' : State),
    Reach (inputOf c.input) o (ctl', σ') → Inv base c entry ctl' σ' d' s' →
    Run base c entry r s' (LiveMemory base c entry d')

/-! ## The statements -/

/-- **The shape of every handler theorem.** For the control points selected by `applies`: a
    machine state at control point `ctl` in model state `σ` finishes with the model's result
    `r`, provided every control point the model reaches *after this step* does.

    Proving an instance: run the code from `ctlPC ctl` along whatever path it takes;
    * if it reaches another dispatch, show `Inv` there for the model state one or more steps
      on (`Reach … (step … ctl σ) _`) and apply the hypothesis;
    * if it reaches `.Lfail` or `.Ldocument_end`'s exit, show `FinalPost` directly — the model's
      step must then have failed or finished (`Result … (step … ctl σ) r` pins `r`). Where the
      model fails because the document ends too early, the kernel may run on into the padding
      and the sentinels before it fails; that is part of the handler's proof. -/
def HandlerStatement (applies : Input → Ctl → Prop) : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State) (ctl : Ctl) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)),
    c.WellFormed → applies (inputOf c.input) ctl →
    Inv base c entry ctl σ d s →
    Result (inputOf c.input) (step (inputOf c.input) ctl σ) r →
    Continues base c entry r (step (inputOf c.input) ctl σ) →
    Run base c entry r s (LiveMemory base c entry d)

/-- A value in an array whose first byte has value class in `classes`. -/
def arrValueOf (classes : List Nat) (inp : Input) : Ctl → Prop
  | .arrValue p => classAt inp p ∈ classes
  | _ => False

/-- A value in an object whose first byte has value class in `classes`. -/
def objValueOf (classes : List Nat) (inp : Input) : Ctl → Prop
  | .objValue p => classAt inp p ∈ classes
  | _ => False

/-- The handler statements, one per stretch of code. Value classes: `0` invalid, `1` digit,
    `2` string, `3` `t`, `4` `f`, `5` `n`, `6` `[`, `7` `{`, `8` `-`. -/
def ArrBadStatement : Prop := HandlerStatement (arrValueOf [0])
def ArrNumberStatement : Prop := HandlerStatement (arrValueOf [1, 8])
def ArrStringStatement : Prop := HandlerStatement (arrValueOf [2])
def ArrLiteralStatement : Prop := HandlerStatement (arrValueOf [3, 4, 5])
def ArrOpenArrayStatement : Prop := HandlerStatement (arrValueOf [6])
def ArrOpenObjectStatement : Prop := HandlerStatement (arrValueOf [7])
def ObjBadStatement : Prop := HandlerStatement (objValueOf [0])
def ObjNumberStatement : Prop := HandlerStatement (objValueOf [1, 8])
def ObjStringStatement : Prop := HandlerStatement (objValueOf [2])
def ObjLiteralStatement : Prop := HandlerStatement (objValueOf [3, 4, 5])
def ObjOpenArrayStatement : Prop := HandlerStatement (objValueOf [6])
def ObjOpenObjectStatement : Prop := HandlerStatement (objValueOf [7])
def ArrContStatement : Prop := HandlerStatement (fun _ ctl => ctl = .arrCont)
def ObjContStatement : Prop := HandlerStatement (fun _ ctl => ctl = .objCont)
def ArrCloseStatement : Prop := HandlerStatement (fun _ ctl => ctl = .arrClose)
def ObjCloseStatement : Prop := HandlerStatement (fun _ ctl => ctl = .objClose)
def DocEndStatement : Prop := HandlerStatement (fun _ ctl => ctl = .docEnd)

/-- **The prologue and the first token** (function entry up to the first dispatch, including
    root scalars): from the entry state of `Stage2CorrectStatement`, the function finishes with
    the model's result, provided every control point the model reaches from `start` does. -/
def StartStatement : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State)
    (idxData : Nat → BitVec 32) (tapeData : Nat → BitVec 64) (strData stackData : List (BitVec 8))
    (r : Option (Array UInt64 × Array UInt8)),
    c.WellFormed → AtEntry base c entry →
    HoldsIndices idxData c.indices →
    strData.length = c.strbufCap → stackData.length = stackBytes →
    Result (inputOf c.input) (start (inputOf c.input)) r →
    Continues base c entry r (start (inputOf c.input)) →
    Run base c entry r entry
      (ReadOnlyMemory c ∗ WritableMemory c entry.sp idxData tapeData strData stackData)

/-- **The machine code computes the model**: what the handler statements and `StartStatement`
    add up to (by induction on the model's run). -/
def Stage2RefinesStatement : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State)
    (idxData : Nat → BitVec 32) (tapeData : Nat → BitVec 64) (strData stackData : List (BitVec 8))
    (r : Option (Array UInt64 × Array UInt8)),
    c.WellFormed → AtEntry base c entry →
    HoldsIndices idxData c.indices →
    strData.length = c.strbufCap → stackData.length = stackBytes →
    Result (inputOf c.input) (start (inputOf c.input)) r →
    Run base c entry r entry
      (ReadOnlyMemory c ∗ WritableMemory c entry.sp idxData tapeData strData stackData)

end SimdJson.Stage2
