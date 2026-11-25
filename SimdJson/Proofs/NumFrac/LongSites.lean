import SimdJson.Proofs.NumFrac.LongGen
import SimdJson.Proofs.NumFrac.DecodesArr
import SimdJson.Proofs.NumFrac.DecodesObj

/-!
# Number mantissa: the long fraction path at `.La_num` and `.Lo_num`
-/

namespace SimdJson.Stage2.NumFrac

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Stage2.NumMant
open SimdJson.Model.Stage2 (digitRun decVal digitVal digitLanes nibbleMask fastMant Mant)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (splat8)

set_option linter.literalFetch false

/-- **The long fraction path at the arr site** (label `41:`, `0x4d8`): label `9:`
    (`0x8e4`) when `fastMant = .generic`, `.Lfail`, or the instruction after `49:`'s
    `ldrb w10, [x12]` (`0x58c`) with `fastMant = .frac true sig f q`. -/
theorem num_frac_long_arr {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (p D il : Nat) (hwf : c.WellFormed) (hp : p < c.input.size)
    (hD : digStart (numRd c) p = D) (hil : digitRun (numRd c) D 16 = il)
    (hpc : s.pc = base + 0x4d8#64) (hrun : s.status = .Running)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : numRd c D = 0x30 → il = 1)
    (hdot : numRd c (D + il) = 0x2e)
    (hfull : digitRun (numRd c) (D + il + 1) (15 - il) = 15 - il)
    (hx10 : s.readReg64 .x10 = (numRd c D).toBitVec.zeroExtend 64)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hx22 : s.readReg64 .x22 = 10000000000000000#64)
    (hx23 : s.readReg64 .x23 = 0x00000001000a0064#64)
    (hv2 : s.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) D))
    (hv16 : s.readVReg128 16#5 = splat8 0x30#8) (hv17 : s.readVReg128 17#5 = splat8 10#8)
    (hv19 : s.readVReg128 19#5 = tableVec 13152) (hv20 : s.readVReg128 20#5 = tableVec 13168)
    (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (hgen : ∀ s' : State, s'.pc = base + 0x8e4#64 → NumKeeps s s' →
      s'.readReg64 .x11 = s.readReg64 .x11 → fastMant (numRd c) p = .generic →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfail : ∀ s' : State, s'.pc = base + Stage2Labels.fail → NumKeeps s s' →
      fastMant (numRd c) p = .fail →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfrac : ∀ (s' : State) (sig f q : Nat), s'.pc = base + 0x58c#64 → NumKeeps s s' →
      fastMant (numRd c) p = .frac true sig f q →
      s'.readReg64 .x14 = BitVec.ofNat 64 sig → s'.readReg64 .x13 = BitVec.ofInt 64 (-(f : Int)) →
      s'.readReg64 .x11 = s.readReg64 .x11 → s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      s'.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post :=
  nf_long_gen base 0x4d8#64 _ _ _ (base + 0x8e4#64) (base + Stage2Labels.fail) c entry d s p D il
    hwf hp hD hil hpc hrun (nm_fetch base nf_decode_0x4d8) (nm_fetch base nf_decode_0x4dc) (nm_fetch base nf_decode_0x4e0) (nm_fetch base nf_decode_0x4e4) (nm_fetch base nf_decode_0x4e8) (nm_fetch base nf_decode_0x4ec) (nm_fetch base nf_decode_0x4f0) (nm_fetch base nf_decode_0x4f4) (nm_fetch base nf_decode_0x4f8) (nm_fetch base nf_decode_0x4fc) (nm_fetch base nf_decode_0x500) (nm_fetch base nf_decode_0x504) (nm_fetch base nf_decode_0x508) (nm_fetch base nf_decode_0x50c) (nm_fetch base nf_decode_0x510) (nm_fetch base nf_decode_0x514) (nm_fetch base nf_decode_0x518) (nm_fetch base nf_decode_0x51c) (nm_fetch base nf_decode_0x520) (nm_fetch base nf_decode_0x524) (nm_fetch base nf_decode_0x528) (nm_fetch base nf_decode_0x52c) (nm_fetch base nf_decode_0x530) (nm_fetch base nf_decode_0x534) (nm_fetch base nf_decode_0x538) (nm_fetch base nf_decode_0x53c) (nm_fetch base nf_decode_0x540) (nm_fetch base nf_decode_0x544) (nm_fetch base nf_decode_0x548) (nm_fetch base nf_decode_0x54c) (nm_fetch base nf_decode_0x550) (nm_fetch base nf_decode_0x554) (nm_fetch base nf_decode_0x558) (nm_fetch base nf_decode_0x55c) (nm_fetch base nf_decode_0x560) (nm_fetch base nf_decode_0x564) (nm_fetch base nf_decode_0x568) (nm_fetch base nf_decode_0x56c) (nm_fetch base nf_decode_0x570) (nm_fetch base nf_decode_0x574) (nm_fetch base nf_decode_0x578) (nm_fetch base nf_decode_0x57c) (nm_fetch base nf_decode_0x580) (nm_fetch base nf_decode_0x584) (nm_fetch base nf_decode_0x588)
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    h1 hlt hz hdot hfull hx10 hx12 hx14 hx21 hx22 hx23 hv2 hv16 hv17 hv19 hv20 hv21 hv22 hv23
    hgen hfail (fun s' sig f q hpc' => hfrac s' sig f q (by rw [hpc']; rfl))

/-- **The long fraction path at the obj site** (label `41:`, `0x1054`): label `9:`
    (`0x14e4`) when `fastMant = .generic`, `.Lfail`, or the instruction after `49:`'s
    `ldrb w10, [x12]` (`0x1108`) with `fastMant = .frac true sig f q`. -/
theorem num_frac_long_obj {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (p D il : Nat) (hwf : c.WellFormed) (hp : p < c.input.size)
    (hD : digStart (numRd c) p = D) (hil : digitRun (numRd c) D 16 = il)
    (hpc : s.pc = base + 0x1054#64) (hrun : s.status = .Running)
    (h1 : 1 ≤ il) (hlt : il < 16) (hz : numRd c D = 0x30 → il = 1)
    (hdot : numRd c (D + il) = 0x2e)
    (hfull : digitRun (numRd c) (D + il + 1) (15 - il) = 15 - il)
    (hx10 : s.readReg64 .x10 = (numRd c D).toBitVec.zeroExtend 64)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 D)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 il)
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hx22 : s.readReg64 .x22 = 10000000000000000#64)
    (hx23 : s.readReg64 .x23 = 0x00000001000a0064#64)
    (hv2 : s.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes (numRd c) D))
    (hv16 : s.readVReg128 16#5 = splat8 0x30#8) (hv17 : s.readVReg128 17#5 = splat8 10#8)
    (hv19 : s.readVReg128 19#5 = tableVec 13152) (hv20 : s.readVReg128 20#5 = tableVec 13168)
    (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (hgen : ∀ s' : State, s'.pc = base + 0x14e4#64 → NumKeeps s s' →
      s'.readReg64 .x11 = s.readReg64 .x11 → fastMant (numRd c) p = .generic →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfail : ∀ s' : State, s'.pc = base + Stage2Labels.fail → NumKeeps s s' →
      fastMant (numRd c) p = .fail →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfrac : ∀ (s' : State) (sig f q : Nat), s'.pc = base + 0x1108#64 → NumKeeps s s' →
      fastMant (numRd c) p = .frac true sig f q →
      s'.readReg64 .x14 = BitVec.ofNat 64 sig → s'.readReg64 .x13 = BitVec.ofInt 64 (-(f : Int)) →
      s'.readReg64 .x11 = s.readReg64 .x11 → s'.readReg64 .x12 = c.buf + BitVec.ofNat 64 q →
      s'.readReg64 .x10 = (numRd c q).toBitVec.zeroExtend 64 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post :=
  nf_long_gen base 0x1054#64 _ _ _ (base + 0x14e4#64) (base + Stage2Labels.fail) c entry d s p D il
    hwf hp hD hil hpc hrun (nm_fetch base nf_decode_0x1054) (nm_fetch base nf_decode_0x1058) (nm_fetch base nf_decode_0x105c) (nm_fetch base nf_decode_0x1060) (nm_fetch base nf_decode_0x1064) (nm_fetch base nf_decode_0x1068) (nm_fetch base nf_decode_0x106c) (nm_fetch base nf_decode_0x1070) (nm_fetch base nf_decode_0x1074) (nm_fetch base nf_decode_0x1078) (nm_fetch base nf_decode_0x107c) (nm_fetch base nf_decode_0x1080) (nm_fetch base nf_decode_0x1084) (nm_fetch base nf_decode_0x1088) (nm_fetch base nf_decode_0x108c) (nm_fetch base nf_decode_0x1090) (nm_fetch base nf_decode_0x1094) (nm_fetch base nf_decode_0x1098) (nm_fetch base nf_decode_0x109c) (nm_fetch base nf_decode_0x10a0) (nm_fetch base nf_decode_0x10a4) (nm_fetch base nf_decode_0x10a8) (nm_fetch base nf_decode_0x10ac) (nm_fetch base nf_decode_0x10b0) (nm_fetch base nf_decode_0x10b4) (nm_fetch base nf_decode_0x10b8) (nm_fetch base nf_decode_0x10bc) (nm_fetch base nf_decode_0x10c0) (nm_fetch base nf_decode_0x10c4) (nm_fetch base nf_decode_0x10c8) (nm_fetch base nf_decode_0x10cc) (nm_fetch base nf_decode_0x10d0) (nm_fetch base nf_decode_0x10d4) (nm_fetch base nf_decode_0x10d8) (nm_fetch base nf_decode_0x10dc) (nm_fetch base nf_decode_0x10e0) (nm_fetch base nf_decode_0x10e4) (nm_fetch base nf_decode_0x10e8) (nm_fetch base nf_decode_0x10ec) (nm_fetch base nf_decode_0x10f0) (nm_fetch base nf_decode_0x10f4) (nm_fetch base nf_decode_0x10f8) (nm_fetch base nf_decode_0x10fc) (nm_fetch base nf_decode_0x1100) (nm_fetch base nf_decode_0x1104)
    (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
    h1 hlt hz hdot hfull hx10 hx12 hx14 hx21 hx22 hx23 hv2 hv16 hv17 hv19 hv20 hv21 hv22 hv23
    hgen hfail (fun s' sig f q hpc' => hfrac s' sig f q (by rw [hpc']; rfl))

end SimdJson.Stage2.NumFrac
