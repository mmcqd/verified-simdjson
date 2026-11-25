import SimdJson.Proofs.NumFrac.ShortGen
import SimdJson.Proofs.NumFrac.DecodesArr
import SimdJson.Proofs.NumFrac.DecodesObj

/-!
# Number mantissa: the short fraction path at `.La_num` and `.Lo_num`
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes nibbleMask fastMant Mant)
open SimdJson.Format.Stage2Tables (pow10Double)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- **The short fraction path at the arr site** (label `4:`, `0x3d0`): label `41:`
    (`0x4d8`) when the 16 bytes hold no terminator after the point, `.Lfail`, or the instruction
    after `ldrb w10, [x12]` (`0x448`) with `fastMant = .frac false sig fl q`. -/
theorem num_frac_short_arr {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (p D il : Nat) (hwf : c.WellFormed) (hp : p < c.input.size)
    (hD : digStart (numRd c) p = D) (hil : digitRun (numRd c) D 16 = il)
    (hpc : s.pc = base + 0x3d0#64) (hrun : s.status = .Running)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : numRd c D = 0x30 → il = 1)
    (hdot : numRd c (D + il) = 0x2e)
    (hx7 : s.readReg64 .x7 = c.tables)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 (nibbleMask (numRd c) D))
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hv2 : s.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) D))
    (hv18 : s.readVReg128 18#5 = tableVec 13136) (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (h41 : ∀ s' : State, s'.pc = base + 0x4d8#64 → NumKeeps s s' →
      digitRun (numRd c) (D + il + 1) (15 - il) = 15 - il →
      s'.readReg64 .x12 = s.readReg64 .x12 → s'.readReg64 .x11 = s.readReg64 .x11 →
      s'.readReg64 .x14 = s.readReg64 .x14 → s'.readReg64 .x10 = s.readReg64 .x10 →
      s'.readVReg128 2#5 = s.readVReg128 2#5 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfail : ∀ s' : State, s'.pc = base + Stage2Labels.fail → NumKeeps s s' →
      fastMant (numRd c) p = .fail →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfrac : ∀ (s' : State) (sig fl q : Nat), s'.pc = base + 0x448#64 → NumKeeps s s' →
      fastMant (numRd c) p = .frac false sig fl q →
      s'.readReg64 .x14 = BitVec.ofNat 64 sig → s'.readReg64 .x13 = BitVec.ofNat 64 fl →
      s'.readReg64 .x11 = s.readReg64 .x11 → s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      s'.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64 →
      s'.readVReg128 1#5 = (BitVec.ofNat 64 (pow10Double fl)).zeroExtend 128 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post :=
  nf_short_gen base 0x3d0#64 _ _ (base + 0x4d8#64) (base + Stage2Labels.fail) c entry d s p D il hwf hp
    hD hil hpc hrun (nm_fetch base nf_decode_0x3d0) (nm_fetch base nf_decode_0x3d4) (nm_fetch base nf_decode_0x3d8) (nm_fetch base nf_decode_0x3dc) (nm_fetch base nf_decode_0x3e0) (nm_fetch base nf_decode_0x3e4) (nm_fetch base nf_decode_0x3e8) (nm_fetch base nf_decode_0x3ec) (nm_fetch base nf_decode_0x3f0) (nm_fetch base nf_decode_0x3f4) (nm_fetch base nf_decode_0x3f8) (nm_fetch base nf_decode_0x3fc) (nm_fetch base nf_decode_0x400) (nm_fetch base nf_decode_0x404) (nm_fetch base nf_decode_0x408) (nm_fetch base nf_decode_0x40c) (nm_fetch base nf_decode_0x410) (nm_fetch base nf_decode_0x414) (nm_fetch base nf_decode_0x418) (nm_fetch base nf_decode_0x41c) (nm_fetch base nf_decode_0x420) (nm_fetch base nf_decode_0x424) (nm_fetch base nf_decode_0x428) (nm_fetch base nf_decode_0x42c) (nm_fetch base nf_decode_0x430) (nm_fetch base nf_decode_0x434) (nm_fetch base nf_decode_0x438) (nm_fetch base nf_decode_0x43c) (nm_fetch base nf_decode_0x440) (nm_fetch base nf_decode_0x444)
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) h1 hlt hz hdot hx7 hx12 hx14
    hx13 hx21 hv2 hv18 hv21 hv22 hv23 h41 hfail
    (fun s' sig fl q hpc' => hfrac s' sig fl q (by rw [hpc']; rfl))

/-- **The short fraction path at the obj site** (label `4:`, `0xec8`): label `41:`
    (`0x1054`) when the 16 bytes hold no terminator after the point, `.Lfail`, or the instruction
    after `ldrb w10, [x12]` (`0xf40`) with `fastMant = .frac false sig fl q`. -/
theorem num_frac_short_obj {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (p D il : Nat) (hwf : c.WellFormed) (hp : p < c.input.size)
    (hD : digStart (numRd c) p = D) (hil : digitRun (numRd c) D 16 = il)
    (hpc : s.pc = base + 0xec8#64) (hrun : s.status = .Running)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : numRd c D = 0x30 → il = 1)
    (hdot : numRd c (D + il) = 0x2e)
    (hx7 : s.readReg64 .x7 = c.tables)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (hx13 : s.readReg64 .x13 = BitVec.ofNat 64 (nibbleMask (numRd c) D))
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hv2 : s.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) D))
    (hv18 : s.readVReg128 18#5 = tableVec 13136) (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (h41 : ∀ s' : State, s'.pc = base + 0x1054#64 → NumKeeps s s' →
      digitRun (numRd c) (D + il + 1) (15 - il) = 15 - il →
      s'.readReg64 .x12 = s.readReg64 .x12 → s'.readReg64 .x11 = s.readReg64 .x11 →
      s'.readReg64 .x14 = s.readReg64 .x14 → s'.readReg64 .x10 = s.readReg64 .x10 →
      s'.readVReg128 2#5 = s.readVReg128 2#5 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfail : ∀ s' : State, s'.pc = base + Stage2Labels.fail → NumKeeps s s' →
      fastMant (numRd c) p = .fail →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfrac : ∀ (s' : State) (sig fl q : Nat), s'.pc = base + 0xf40#64 → NumKeeps s s' →
      fastMant (numRd c) p = .frac false sig fl q →
      s'.readReg64 .x14 = BitVec.ofNat 64 sig → s'.readReg64 .x13 = BitVec.ofNat 64 fl →
      s'.readReg64 .x11 = s.readReg64 .x11 → s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      s'.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64 →
      s'.readVReg128 1#5 = (BitVec.ofNat 64 (pow10Double fl)).zeroExtend 128 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post :=
  nf_short_gen base 0xec8#64 _ _ (base + 0x1054#64) (base + Stage2Labels.fail) c entry d s p D il hwf hp
    hD hil hpc hrun (nm_fetch base nf_decode_0xec8) (nm_fetch base nf_decode_0xecc) (nm_fetch base nf_decode_0xed0) (nm_fetch base nf_decode_0xed4) (nm_fetch base nf_decode_0xed8) (nm_fetch base nf_decode_0xedc) (nm_fetch base nf_decode_0xee0) (nm_fetch base nf_decode_0xee4) (nm_fetch base nf_decode_0xee8) (nm_fetch base nf_decode_0xeec) (nm_fetch base nf_decode_0xef0) (nm_fetch base nf_decode_0xef4) (nm_fetch base nf_decode_0xef8) (nm_fetch base nf_decode_0xefc) (nm_fetch base nf_decode_0xf00) (nm_fetch base nf_decode_0xf04) (nm_fetch base nf_decode_0xf08) (nm_fetch base nf_decode_0xf0c) (nm_fetch base nf_decode_0xf10) (nm_fetch base nf_decode_0xf14) (nm_fetch base nf_decode_0xf18) (nm_fetch base nf_decode_0xf1c) (nm_fetch base nf_decode_0xf20) (nm_fetch base nf_decode_0xf24) (nm_fetch base nf_decode_0xf28) (nm_fetch base nf_decode_0xf2c) (nm_fetch base nf_decode_0xf30) (nm_fetch base nf_decode_0xf34) (nm_fetch base nf_decode_0xf38) (nm_fetch base nf_decode_0xf3c)
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) h1 hlt hz hdot hx7 hx12 hx14
    hx13 hx21 hv2 hv18 hv21 hv22 hv23 h41 hfail
    (fun s' sig fl q hpc' => hfrac s' sig fl q (by rw [hpc']; rfl))

end SimdJson.Stage2.NumFrac
