import SimdJson.Proofs.ObjNum.Push
import SimdJson.Proofs.ObjNum.Bounds

/-!
# Numbers in objects: the entry points between the pieces

The handler's proof is cut at the points where several paths meet; at each, what has to be
shown is a `Prop` over the machine state there:

* `OnEl pc good`: one of the three inline conversions (`21:` `0x1110`, `22:` `0x13b8`,
  `23:` `0x1450`), for a scan result `.el sig e q` whose byte at `q` satisfies `good`;
* `OnExp`: the exponent parser (`6:` `0x12dc`);
* `OnGen`: `9:` (`0x14e4`, `bl .Lnum_generic0`).

Also `on_fail` (`.Lfail` with `InvExceptPC`), `on_fail_r` (the model fails with the fast
parser) and the scan's relation to the mantissa.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastMant fastExp FastScan Mant isTerminator
  isExpChar)
open SimdJson.Stage2.NumMant (numRd negBit)

/-- The inline conversion at `base + pc`. -/
def OnEl (base : BitVec 64) (c : Call) (entry : State) (p : Nat) (σ : S)
    (r : Option (Array UInt64 × Array UInt8)) (d : Data) (pc : BitVec 64)
    (good : UInt8 → Prop) : Prop :=
  ∀ (s : State) (sig : Nat) (e : Int) (q : Nat), s.pc = base + pc → s.status = .Running →
    InvExceptPC base c entry .objCont σ d s → s.readReg64 .x9 = BitVec.ofNat 64 p →
    s.readReg64 .x11 = negBit (numRd c) p →
    s.readReg64 .x14 = BitVec.ofNat 64 sig → s.readReg64 .x13 = BitVec.ofInt 64 e →
    -2 ^ 63 ≤ e → e < 2 ^ 63 →
    fastScan (numRd c) p = .el sig e q → good (numRd c q) →
    Run base c entry r s (LiveMemory base c entry d)

/-- The exponent parser at `6:` (`0x12dc`), `x12` pointing at the `e`/`E` at `x`. -/
def OnExp (base : BitVec 64) (c : Call) (entry : State) (p : Nat) (σ : S)
    (r : Option (Array UInt64 × Array UInt8)) (d : Data) : Prop :=
  ∀ (s : State) (sig : Nat) (ebase : Int) (x : Nat), s.pc = base + 0x12dc#64 →
    s.status = .Running →
    InvExceptPC base c entry .objCont σ d s → s.readReg64 .x9 = BitVec.ofNat 64 p →
    s.readReg64 .x11 = negBit (numRd c) p →
    s.readReg64 .x12 = c.buf + BitVec.ofNat 64 x → x ≤ p + 22 →
    s.readReg64 .x14 = BitVec.ofNat 64 sig → s.readReg64 .x13 = BitVec.ofInt 64 ebase →
    -20 ≤ ebase → ebase ≤ 0 →
    fastScan (numRd c) p = fastExp (numRd c) sig ebase x →
    Run base c entry r s (LiveMemory base c entry d)

/-- `9:` (`0x14e4`): the generic parser. -/
def OnGen (base : BitVec 64) (c : Call) (entry : State) (p : Nat) (σ : S)
    (r : Option (Array UInt64 × Array UInt8)) (d : Data) : Prop :=
  ∀ (s : State), s.pc = base + 0x14e4#64 → s.status = .Running →
    InvExceptPC base c entry .objCont σ d s → s.readReg64 .x9 = BitVec.ofNat 64 p →
    s.readReg64 .x11 = negBit (numRd c) p →
    Run base c entry r s (LiveMemory base c entry d)

/-- `.Lfail` from a state with `InvExceptPC`. -/
theorem on_fail {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s : State} (hinv : InvExceptPC base c entry cont σ d s)
    (hpc : s.pc = base + Stage2Labels.fail) (hrun : s.status = .Running) :
    Run base c entry none s (LiveMemory base c entry d) :=
  fail_exit base c entry d s hpc hrun (by simpa [InvExceptPC] using hinv.sp) hinv.sp_aligned
    (by simpa [InvExceptPC] using hinv.x18)
    (fun i h1 h2 => by simpa [InvExceptPC] using hinv.vregs i h1 h2) hinv.sized

/-- When the fast parser rejects, so does the model. -/
theorem on_fail_r {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} (hS : OnSetup base c entry p σ r)
    (h : fastScan (numRd c) p = .fail) : r = none := by
  have hf := on_fast c p hS.wf hS.hp
  have : fastNumber (inputOf c.input) (numRd c) p = .fail := by
    simp only [fastNumber, h]
  rw [this] at hf
  exact hS.r_none hf

/-- The scan is the mantissa followed by the tail. -/
theorem on_scan_mant (c : Call) (p : Nat) {m : Mant} (h : fastMant (numRd c) p = m) :
    fastScan (numRd c) p = m.tail (numRd c) := by
  rw [SimdJson.Model.Stage2.fastScan_eq_mant, h]

/-- `negBit` is the sign the model reads. -/
theorem on_negBit (c : Call) (p : Nat) (hp : p < c.input.size) :
    negBit (numRd c) p = if (byte (inputOf c.input) p == 0x2d) = true then 1#64 else 0#64 := by
  simp only [negBit, NumMant.numRd_lt c hp]

end SimdJson.Stage2
