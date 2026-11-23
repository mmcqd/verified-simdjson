import Std.Tactic.BVDecide
import Arm64.Trusted.ISA.Semantics
import SimdJson.Spec.Stage1
import SimdJson.Generated.SmokeCode

/-!
# End-to-End Smoke Test: Native macOS Mach-O `PMULL` Prefix-XOR

Verifies the exact 5 AArch64 machine-code words extracted from `build/smoke.o`
(assembled by Apple `clang` and benchmarked natively on this Mac) against
DeepMind's `arm64-semantics`.
-/

namespace SimdJson.Proofs

open Arm64 SimdJson.Spec SimdJson.Generated

/-- Execute a straight-line list of 32-bit instruction words using `Arm64.decode` and `Arm64.execInst`. -/
def execWords (words : List (BitVec 32)) (s : State) : Option State :=
  words.foldlM (fun st w =>
    match decode w with
    | some inst => some (execInst inst st)
    | none => none) s

/-- Every word in `prefixXorWords` decodes cleanly under `arm64-semantics`. -/
theorem prefixXorWords_all_decode :
    (prefixXorWords.map decode).all Option.isSome = true := by
  decide

/-- Concrete execution checks on `arm64-semantics`. -/
theorem prefixXor_smoke_vec1 :
    let s0 : State := { ({} : State) with regs := RegFile.empty.write 0#5 0x0000001000000002#64 }
    (execWords prefixXorWords s0).map (fun s => s.regs.read 0#5) =
      some (prefixXor 0x0000001000000002#64) := by
  decide

theorem prefixXor_smoke_vec2 :
    let s0 : State := { ({} : State) with regs := RegFile.empty.write 0#5 0xdeadbeefcafebabe#64 }
    (execWords prefixXorWords s0).map (fun s => s.regs.read 0#5) =
      some (prefixXor 0xdeadbeefcafebabe#64) := by
  decide

/-- Core algebraic identity: 64×64 polynomial multiplication by `0xFFFFFFFFFFFFFFFF`
    truncated to 64 bits equals `prefixXor x` for all `x : BitVec 64`. -/
theorem polyMul_allOnes_eq_prefixXor (x : BitVec 64) :
    (polyMul 64 x 0xffffffffffffffff#64).truncate 64 = prefixXor x := by
  unfold polyMul prefixXor
  simp only [List.range_succ_eq_map, List.range_zero, List.map_nil, List.map_cons,
    List.foldl_cons, List.foldl_nil]
  bv_decide

/-- Universal theorem over ALL `x : BitVec 64` and arbitrary initial machine state `s0`:
    executing the exact 5 assembled AArch64 words from `build/smoke.o`:
    1. decodes without error,
    2. puts `prefixXor x` in `x0`,
    3. returns to `LR` (`x30`), and
    4. preserves `x18` (macOS platform register) and `sp`. -/
theorem prefixXor_macho_correct (s0 : State) (x : BitVec 64)
    (hx0 : s0.regs.read 0#5 = x) :
    ∃ s1, execWords prefixXorWords s0 = some s1 ∧
      s1.regs.read 0#5 = prefixXor x ∧
      s1.pc = s0.regs.read 30#5 ∧
      s1.regs.read 18#5 = s0.regs.read 18#5 ∧
      s1.sp = s0.sp := by
  have hd0 : decode 0x9e670000#32 = some (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) := by decide
  have hd1 : decode 0x2f07e7e1#32 = some (.simdImmShift false true 0#4 7#3 28#5 31#5 1#5) := by decide
  have hd2 : decode 0x0ee1e000#32 = some (.simdPmull false true 1#5 0#5 0#5) := by decide
  have hd3 : decode 0x9e660000#32 = some (.fmovGprVec true 1#2 0#2 6#3 0#5 0#5) := by decide
  have hd4 : decode 0xd65f03c0#32 = some (.ret (.gpr 30#5)) := by decide
  simp only [execWords, prefixXorWords, List.foldlM, bind, Option.bind, hd0, hd1, hd2, hd3, hd4]
  have hstep0 : ∀ s : State,
      execInst (.fmovGprVec true 1#2 0#2 7#3 0#5 0#5) s =
        (s.writeVReg64 0#5 (s.readReg64 (.gpr 0#5))).advancePC := fun _ => rfl
  have hstep1 : ∀ s : State,
      execInst (.simdImmShift false true 0#4 7#3 28#5 31#5 1#5) s =
        (s.writeVReg128 1#5 ((0xffffffffffffffff#64).zeroExtend 128)).advancePC := fun _ => rfl
  have hstep2 : ∀ s : State,
      execInst (.simdPmull false true 1#5 0#5 0#5) s =
        (s.writeVReg128 0#5 (evalPmull false true (s.readVReg128 0#5) (s.readVReg128 1#5))).advancePC := fun _ => rfl
  have hstep3 : ∀ s : State,
      execInst (.fmovGprVec true 1#2 0#2 6#3 0#5 0#5) s =
        (s.writeReg64 (.gpr 0#5) (s.readVReg64 0#5)).advancePC := fun _ => rfl
  have hstep4 : ∀ s : State,
      execInst (.ret (.gpr 30#5)) s =
        s.setPC (s.readReg64 (.gpr 30#5)) := fun _ => rfl
  rw [hstep0, hstep1, hstep2, hstep3, hstep4]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp [State.readReg64, State.writeReg64, State.readVReg128, State.writeVReg128,
      State.readVReg64, State.writeVReg64, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, VRegFile.read, VRegFile.write, evalPmull]
    simp only [RegFile.read] at hx0
    rw [hx0]
    exact polyMul_allOnes_eq_prefixXor x
  · simp [State.readReg64, State.writeReg64, State.writeVReg128, State.writeVReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write]
  · simp [State.writeReg64, State.writeVReg128, State.writeVReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write]
  · simp [State.writeReg64, State.writeVReg128, State.writeVReg64,
      State.advancePC, State.setPC]

end SimdJson.Proofs
