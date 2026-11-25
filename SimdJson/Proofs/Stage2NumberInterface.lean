import SimdJson.Model.Stage2Number
import SimdJson.Proofs.Stage2Interface

/-!
# Stage 2 numbers: contracts of the three number routines

The number handlers (`ArrNumberStatement`, `ObjNumberStatement`) and the root-scalar path of
`StartStatement` share three routines that are entered by `bl` or by a tail branch and come
back with `ret`:

| label                      | computes (see `Model/Stage2Number.lean`) |
|----------------------------|------------------------------------------|
| `.Lfloat_exact_fallback`   | `exactFallback`                          |
| `.Leisel_lemire_fast`      | `elSlow`                                 |
| `.Lnum_generic`            | `genericNumber`                          |

This file fixes their contracts, in the continuation-passing style of `Stage2Interface.lean`, so
that the routines and their callers can be proved independently. It also states the one fact
about the machine's floating-point arithmetic the fast parser relies on (`ClingerStatement`).

Each routine is entered somewhere inside a handler, when the number about to be written is the
only thing missing before the control point `cont` that follows the value (`.arrCont`,
`.objCont`, or `.docEnd` for a number that is the whole document). Its contract is:

* **before**: everything `Inv` says at `cont` holds for the current model state `σ`, except
  that the program counter is at the routine (`InvExceptPC`); the tape has room for two more
  words; `w9` is the number's position; `x30` is the return address; plus the routine's own
  arguments. Nothing is assumed about the other temporaries.
* **after**, if the pure function returns a number: the machine is at the return address and
  everything `Inv` says at `cont` holds for `pushNumber σ number` — in particular the two tape
  words are written, `x4` is advanced, and every register `Inv` mentions is intact (the callers
  need nothing else: they go on to `cont`, to a close, or over a comma to the next value, all of
  which use only those registers).
* if the pure function returns `none`, the routine has branched to `.Lfail` with the frame
  intact, so the function returns `-1`: the caller must know that the model fails (`r = none`).

Nothing here is trusted: these are intermediate definitions, and a mistake in them shows up as a
statement that cannot be proved (report it; do not patch around it).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte pushNumber
  exactFallback elSlow genericNumber clingerBits)

/-- Everything `Inv` says at control point `cont` in model state `σ`, except where the program
    counter is: the machine is inside a handler, about to complete the step that leads to
    `cont`. (At `.arrCont`, `.objCont` and `.docEnd`, `Inv` constrains no temporary register.) -/
def InvExceptPC (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data)
    (s : State) : Prop :=
  Inv base c entry cont σ d (s.setPC (ctlPC base (inputOf c.input) cont))

/-- The control points whose `Inv` constrains no temporary register and reserves no tape or
    string-buffer room: the ones a scalar can lead to. (For a member key, which leads to no
    control point of its own, callers use `.objCont`.) -/
def AfterScalar (cont : Ctl) : Prop := cont = .arrCont ∨ cont = .objCont ∨ cont = .docEnd

/-- What a routine owes its caller: if the model state after it is `result`, the function
    finishes correctly from the state the routine returns in (at `ret`, with everything `Inv`
    says at `cont` for the new model state); if the routine rejects, the model must have
    failed. -/
def RoutineReturns (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl)
    (r : Option (Array UInt64 × Array UInt8)) (ret : BitVec 64) (result : Option S) : Prop :=
  match result with
  | some σ' =>
    ∀ (d' : Data) (s' : State),
      InvExceptPC base c entry cont σ' d' s' →
      s'.pc = ret →
      Run base c entry r s' (LiveMemory base c entry d')
  | none => r = none

/-- **`.Lfloat_exact_fallback`**: entered (by a tail branch, with the function's own frame as
    `sp`) with `w9` the position of a number; writes `exactFallback` of it and returns to `x30`,
    or rejects. Uses the 2,048 bytes below the frame (`Data.low`). -/
def FallbackRoutineStatement : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat),
    c.WellFormed → AfterScalar cont →
    InvExceptPC base c entry cont σ d s →
    s.pc = base + Stage2Labels.float_exact_fallback →
    σ.tape.size + 2 ≤ 2 * σ.k + 1 →
    p < c.input.size → s.readReg64 .x9 = BitVec.ofNat 64 p →
    RoutineReturns base c entry cont r (s.readReg64 .x30)
      ((exactFallback (inputOf c.input) p).map (fun bits => pushNumber σ (.double bits))) →
    Run base c entry r s (LiveMemory base c entry d)

/-- **`.Leisel_lemire_fast`**: entered with `x14` the significand, `x10` the decimal exponent
    (any 64-bit signed value), `x11` the sign (`0` or `1`) and `w9` the number's position (for
    the exact fallback); writes `elSlow` and returns to `x30`, or rejects. -/
def ElRoutineStatement : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p sig : Nat) (e : Int) (neg : Bool),
    c.WellFormed → AfterScalar cont →
    InvExceptPC base c entry cont σ d s →
    s.pc = base + Stage2Labels.eisel_lemire_fast →
    σ.tape.size + 2 ≤ 2 * σ.k + 1 →
    p < c.input.size → s.readReg64 .x9 = BitVec.ofNat 64 p →
    sig < 2 ^ 64 → s.readReg64 .x14 = BitVec.ofNat 64 sig →
    -2 ^ 63 ≤ e → e < 2 ^ 63 → s.readReg64 .x10 = BitVec.ofInt 64 e →
    s.readReg64 .x11 = (if neg then 1#64 else 0#64) →
    RoutineReturns base c entry cont r (s.readReg64 .x30)
      ((elSlow (inputOf c.input) p neg sig e).map (fun bits => pushNumber σ (.double bits))) →
    Run base c entry r s (LiveMemory base c entry d)

/-- **`.Lnum_generic`**: entered with `w9` the number's position, `x11` whether its first byte
    is `-`, and `x15 = 2` for a number that is the whole document, `0` otherwise
    (`.Lnum_generic0` is the instruction before, which sets `x15 = 0`); writes `genericNumber`
    and returns to `x30`, or rejects. -/
def GenericRoutineStatement : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat) (root : Bool),
    c.WellFormed → AfterScalar cont →
    InvExceptPC base c entry cont σ d s →
    s.pc = base + Stage2Labels.num_generic →
    σ.tape.size + 2 ≤ 2 * σ.k + 1 →
    p < c.input.size → s.readReg64 .x9 = BitVec.ofNat 64 p →
    s.readReg64 .x11 = (if byte (inputOf c.input) p == 0x2d then 1#64 else 0#64) →
    s.readReg64 .x15 = (if root then 2#64 else 0#64) →
    RoutineReturns base c entry cont r (s.readReg64 .x30)
      ((genericNumber (inputOf c.input) p root).map (pushNumber σ)) →
    Run base c entry r s (LiveMemory base c entry d)

/-- **One floating-point division is exact enough** (Clinger's fast path; to be proved from the
    ISA model's `fixedToFp` and `fpDiv`): for a significand below `10^14` and `1 ≤ f ≤ 13`,
    `ucvtf` of the significand divided (`fdiv`) by the table's `double(10^f)` is the double
    nearest `sig / 10^f`. Both operands are exactly representable, so this is the correct
    rounding of the quotient. -/
def ClingerStatement : Prop :=
  ∀ (sig f : Nat), sig < 10 ^ 14 → 1 ≤ f → f ≤ 13 →
    (fpDiv64 (evalFixedToFp64_64 true 0 (BitVec.ofNat 64 sig))
      (BitVec.ofNat 64 (Stage2Tables.pow10Double f))).toNat = clingerBits sig f

end SimdJson.Stage2
