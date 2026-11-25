import SimdJson.Model.Stage2String
import SimdJson.Proofs.Stage2NumberInterface

/-!
# Stage 2 strings: the contract of `.Lstring_slow`

Every string — array element, member value, member key, root string — is handled by a copy of
the macro `STRING`, which copies an escape-free string of at most 32 bytes inline and otherwise
calls `.Lstring_slow` (`bl`), which handles long strings (`.Lstring_copy_long`) and strings with
escapes (`.Lu_seg` …) and comes back with `ret`. There are fifteen call sites. This file fixes
the routine's contract, in the style of `Stage2NumberInterface.lean`, so that the routine and
the handlers can be proved independently.

The routine is entered after the macro has read the closing quote's index entry: `x2` is one
entry further than the model state `σ` says. So the "before" condition is `Inv` at `cont` for
`σ` except for the program counter *and `x2`*. If the entry read was a sentinel (`σ.k` is the
number of indices: the document ended inside the token stream) the routine rejects at its first
comparison; `stringAt` is `none` then, so this needs no separate case.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte stringAt)

/-- **`.Lstring_slow`**: the string whose opening quote is at `p` (the index entry before the
    cursor of `σ`), entered with

    * `w9 = p`, `x11` = the next index entry (the closing quote, or a sentinel), `x2` already
      past it, `x30` the return address;
    * if that entry is at or before the backslash cursor `x8` (the string has no escape, so the
      macro got as far as computing the length): `w12` = the string's length, more than 32;
    * string-buffer room as at a value (`StateOk.str_room` with three bytes pending).

    It appends the string as `stringAt` says and returns to `x30` with `x2` restored to one past
    the closing quote's entry, or rejects. -/
def StringSlowStatement : Prop :=
  ∀ (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat),
    c.WellFormed → AfterScalar cont →
    InvExceptPC base c entry cont σ d
      (s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))) →
    s.pc = base + Stage2Labels.string_slow →
    s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)) →
    (inputOf c.input).idx.getD (σ.k - 1) 0 = p → byte (inputOf c.input) p = 0x22 →
    s.readReg64 .x9 = BitVec.ofNat 64 p →
    s.readReg64 .x11 = BitVec.ofNat 64 (idxFinal c σ.k).toNat →
    (σ.k < c.indices.size → (idxFinal c σ.k).toNat ≤ (s.readReg64 .x8).toNat →
      32 < (idxFinal c σ.k).toNat - p - 1 ∧
      s.readReg64 .x12 = BitVec.ofNat 64 ((idxFinal c σ.k).toNat - p - 1)) →
    σ.str.size + 3 ≤ 3 * (p + 1) →
    RoutineReturns base c entry cont r (s.readReg64 .x30) (stringAt (inputOf c.input) σ p) →
    Run base c entry r s (LiveMemory base c entry d)

end SimdJson.Stage2
