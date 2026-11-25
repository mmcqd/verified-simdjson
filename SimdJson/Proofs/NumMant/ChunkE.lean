import SimdJson.Proofs.NumMant.ChunkE3

/-!
# Number mantissa: the short integer conversion (1 to 15 digits)
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte digitRun decVal digitVal digitLanes nibbleMask
  fastMant Mant)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (lane8 lane64 splat8 tbl16 add16)

set_option linter.literalFetch false

theorem chunkE {target_pc : BitVec 64} {post : State → SepProp → Prop} {P : SepProp}
    (base k : BitVec 64) (s : State) (rd : Nat → UInt8) (buf : BitVec 64) (D K : Nat)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.logicalShift .W32 .ORR (.gpr 13#5) .xzr (.gpr 15#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.addSubImm .W32 .SUB (.gpr 15#5) (.gpr 14#5) 16#12 false))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) = some (.simdInsDup true false 1#5 1#4 15#5 6#5))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.simdThreeSame true false 0#2 6#5 16#5 18#5 4#5))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) = some (.simdTbl true 4#5 0#2 false 2#5 4#5))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.simdThreeSame true false 0#2 21#5 19#5 4#5 4#5))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) = some (.simdTwoRegMisc true true 0#2 2#5 4#5 4#5))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.simdThreeSame true false 1#2 22#5 19#5 4#5 4#5))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) = some (.simdTwoRegMisc true true 1#2 2#5 4#5 4#5))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.simdThreeSame true false 2#2 23#5 19#5 4#5 4#5))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.simdThreeSame true false 2#2 4#5 23#5 4#5 4#5))
    (hf11 : (machineCode base).fetch (base + (k + 44#64)) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 14#5) .LSL 0))
    (hf12 : (machineCode base).fetch (base + (k + 48#64)) = some (.fmovGprVec true 1#2 0#2 6#3 4#5 14#5))
    (hf13 : (machineCode base).fetch (base + (k + 52#64)) =
      some (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 14#5) 32 63))
    (hf14 : (machineCode base).fetch (base + (k + 56#64)) =
      some (.dataProc3 .W64 .UMADDL (.gpr 14#5) (.gpr 14#5) (.gpr 21#5) (.gpr 10#5)))
    (hK1 : 1 ≤ K) (hK : K ≤ 15) (hdig : ∀ j, j < K → isDigit (rd (D + j)) = true)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 K)
    (hx15 : s.readReg64 .x15 = (rd (D + K)).toBitVec.zeroExtend 64)
    (hx12 : s.readReg64 .x12 = buf + BitVec.ofNat 64 D)
    (hx21 : s.readReg64 .x21 = 100000000#64)
    (hv2 : s.readVReg128 2#5 = BitVec.ofNat 128 (digitLanes rd D))
    (hv18 : s.readVReg128 18#5 = tableVec 13136) (hv21 : s.readVReg128 21#5 = tableVec 13184)
    (hv22 : s.readVReg128 22#5 = tableVec 13200) (hv23 : s.readVReg128 23#5 = tableVec 13216)
    (hnext : ∀ s' : State, s'.pc = base + (k + 60#64) → s'.status = .Running → s'.sp = s.sp →
      s'.readReg64 .x14 = BitVec.ofNat 64 (decVal rd D K) →
      s'.readReg64 .x13 = (rd (D + K)).toBitVec.zeroExtend 64 →
      s'.readReg64 .x12 = buf + BitVec.ofNat 64 (D + K) →
      (∀ r : Reg, r ∉ [Reg.x10, .x12, .x13, .x14, .x15] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → s'.readVReg128 i = s.readVReg128 i) →
      SepWP (machineCode base) target_pc s' P post) :
    SepWP (machineCode base) target_pc s P post := by
  refine chunkE1 base k s rd D K hpc hrun hf0 hf1 hf2 hf3 hf4 hK hx14 hx15 hv2 hv18 ?_
  intro s1 X h1pc h1run h1sp hX8 h1x13 h1v4 h1r h1v
  have hconv := short_conv rd D K hK1 hK hdig X hX8
  refine chunkE2 base (k + 20#64) s1 _ h1pc h1run hf5
    (by rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]; exact hf6)
    (by rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]; exact hf7)
    (by rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]; exact hf8)
    (by rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]; exact hf9)
    (by rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]; exact hf10) h1v4
    (by rw [h1v _ (by decide)]; exact hv21) (by rw [h1v _ (by decide)]; exact hv22)
    (by rw [h1v _ (by decide)]; exact hv23) ?_
  intro s2 h2pc h2run h2sp h2v4 h2r h2v
  refine chunkE3 base (k + 44#64) s2 _ buf D K _ (by rw [h2pc, BitVec.add_assoc]; rfl)
    h2run hf11
    (by rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]; exact hf12)
    (by rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]; exact hf13)
    (by rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]; exact hf14)
    (by rw [h2r, h1r _ (by simp), hx14]) (by rw [h2r, h1r _ (by simp), hx12])
    (by rw [h2r, h1r _ (by simp), hx21]) h2v4 hconv ?_
  intro s3 h3pc h3run h3sp h3x14 h3x12 h3r h3v
  refine hnext s3 (by rw [h3pc, BitVec.add_assoc]; rfl) h3run (by rw [h3sp, h2sp, h1sp]) h3x14
    (by rw [h3r _ (by simp), h2r, h1x13]) h3x12 ?_ ?_
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h3r _ (by simp [hr.1, hr.2.1, hr.2.2.2.1]), h2r, h1r _ (by simp [hr.2.2.1, hr.2.2.2.2])]
  · intro i hi
    rw [h3v, h2v _ (by intro e; subst e; simp at hi), h1v _ hi]

end SimdJson.Stage2.NumMant
