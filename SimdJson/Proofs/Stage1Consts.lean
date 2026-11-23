import SimdJson.Proofs.NeonSteps

/-!
# Loop-Invariant Register Constants of `_simdjson_stage1_lut`

Shared vocabulary for the block proofs: the vector / scalar constants that the setup code at
`.Lsetup_consts` establishes once and that every later block reads but never writes.
-/

namespace SimdJson.Proofs.Stage1Consts

open Arm64 SimdJson.Proofs.NeonSteps

/-- `v8`: UTF-8 `byte_1_high` table (bit 0 ↔ 5 swapped). -/
def utf8Tbl1HiVec : BitVec 128 := 0xe02c203001010101#64 ++ 0x0202020202020202#64

/-- `v9`: UTF-8 `byte_1_low` table. -/
def utf8Tbl1LoVec : BitVec 128 := 0xe3e3ebe3e3e3e3e3#64 ++ 0xe3e3e363232333b7#64

/-- `v10`: UTF-8 `byte_2_high` table (bit 0 ↔ 5 swapped). -/
def utf8Tbl2HiVec : BitVec 128 := 0x202020205b5b5797#64 ++ 0x2020202020202020#64

/-- `v26`: Stage 1A low-nibble class table. -/
def lowTblVec : BitVec 128 := 0x0000114410090100#64 ++ 0x0000000000200002#64

/-- `v27`: Stage 1A high-nibble class table. -/
def highTblVec : BitVec 128 := 0x0000000000000000#64 ++ 0x1000500008260001#64

/-- The registers that hold loop-invariant constants from the end of setup (just before `.Lmain_loop`) until
    `.Lfinish`. `lutBase` is the caller's LUT pointer (`x3` on entry). -/
structure LoopConsts (lutBase : BitVec 64) (s : State) : Prop where
  v8  : s.readVReg128 8#5  = utf8Tbl1HiVec
  v9  : s.readVReg128 9#5  = utf8Tbl1LoVec
  v10 : s.readVReg128 10#5 = utf8Tbl2HiVec
  v11 : s.readVReg128 11#5 = splat8 0x0d#8
  v24 : s.readVReg128 24#5 = bitMaskVec
  v25 : s.readVReg128 25#5 = splat8 0x0f#8
  v26 : s.readVReg128 26#5 = lowTblVec
  v27 : s.readVReg128 27#5 = highTblVec
  v28 : s.readVReg128 28#5 = splat8 0x1f#8
  v29 : s.readVReg128 29#5 = splat8 0x5c#8
  v30 : s.readVReg128 30#5 = splat8 0x60#8
  v31 : s.readVReg128 31#5 = (0xffffffffffffffff#64).zeroExtend 128
  x25 : s.readReg64 (.gpr 25#5) = 0x0303030303030303#64
  x29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64
  x28 : s.readReg64 (.gpr 28#5) = lutBase
  x27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64
  x30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64
  x20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64

end SimdJson.Proofs.Stage1Consts
