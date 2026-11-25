import SimdJson.Proofs.NumMant.Decodes

/-!
# Number mantissa: the NEON instructions of `NUMBER`'s integer paths

Result functions and `execInstWithSvc` equations for the vector instructions that the Stage 1
library (`NeonSteps.lean`) and `Stage2Basic.lean` do not cover: `sub.16b`, `shrn.8b #4`,
`dup.16b` from a W register, `add.8b`, `mul` (16B/8H/4S), `uaddlp` (8H/4S), `addp.4s`, and the
two-register `tbl` (16B/8B). Plus one generic `SepWP` step at `base + k`.
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib

/-- `sub.16b`. -/
def sub16 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true 8 vn vm (fun a b => a - b)

/-- `add.8b`. -/
def add8 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes false 8 vn vm (fun a b => a + b)

/-- `mul` on 16B (`esize = 8`), 8H (`16`) or 4S (`32`). -/
def mulV (esize : Nat) (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true esize vn vm (fun a b => a * b)

/-- `dup.16b vd, w`: every byte lane is the low byte of `x`. -/
def dup16 (x : BitVec 64) : BitVec 128 :=
  mapSimdLanes true 8 0#128 (fun _ => x.zeroExtend 128 &&& ((1#128 <<< 8) - 1#128))

/-- `shrn.8b vd, vn.8h, #4`. -/
def shrn4 (vn : BitVec 128) : BitVec 128 :=
  narrowSimdLanes false 8 0#128 vn (fun wide =>
    intToSimdLane 8 (aslRShr (simdLaneUInt 16 wide) 4 false))

/-- `uaddlp` from `esize`-bit lanes (`.8h` from `.16b`: `esize = 8`; `.4s` from `.8h`: `16`). -/
def uaddlp (esize : Nat) (vn : BitVec 128) : BitVec 128 :=
  (List.range (128 / (2 * esize))).foldl (fun acc e =>
    let p0 := getSimdLane vn esize (2 * e)
    let p1 := getSimdLane vn esize (2 * e + 1)
    acc ||| (intToSimdLane (2 * esize) (simdLaneUInt esize p0 + simdLaneUInt esize p1) <<<
      (e * (2 * esize)))) 0#128

/-- `addp.4s vd, vn, vm`. -/
def addp4 (vn vm : BitVec 128) : BitVec 128 :=
  let pairLane (i : Nat) : BitVec 128 :=
    let src := if i < 2 then vn else vm
    let j := if i < 2 then i else i - 2
    (getSimdLane src 32 (2 * j) + getSimdLane src 32 (2 * j + 1)) &&& ((1#128 <<< 32) - 1#128)
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:4] do
      acc := acc ||| (pairLane i <<< (i * 32))
    return acc

/-- `tbl` on `elems` lanes with `len + 1` table registers starting at `rn`, read through `R`
    (exactly as `execInstWithSvc` computes it). -/
def tblN (elems len : Nat) (R : BitVec 5 → BitVec 128) (rn : BitVec 5) (idxV : BitVec 128) :
    BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:elems] do
      let idx := ((idxV >>> (i * 8)) &&& 0xff#128).toNat
      let b : BitVec 128 :=
        if idx < 16 * (len + 1) then
          (R (rn + BitVec.ofNat 5 (idx / 16)) >>> ((idx % 16) * 8)) &&& 0xff#128
        else 0#128
      acc := acc ||| (b <<< (i * 8))
    return acc

theorem exec_sub16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 rm 0b10000#5 rn rd) s =
      (s.writeVReg128 rd (sub16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem exec_add8 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame false false 0#2 rm 0b10000#5 rn rd) s =
      (s.writeVReg128 rd (add8 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem exec_mul16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 0#2 rm 0b10011#5 rn rd) s =
      (s.writeVReg128 rd (mulV 8 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem exec_mul8h (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 1#2 rm 0b10011#5 rn rd) s =
      (s.writeVReg128 rd (mulV 16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem exec_mul4s (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 rm 0b10011#5 rn rd) s =
      (s.writeVReg128 rd (mulV 32 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem exec_dup16 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdInsDup true false 1#5 1#4 rn rd) s =
      (s.writeVReg128 rd (dup16 (s.readReg64 (Reg.fromZRBits rn)))).advancePC := rfl

theorem exec_shrn4 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdImmShift false false 1#4 4#3 16#5 rn rd) s =
      (s.writeVReg128 rd (shrn4 (s.readVReg128 rn))).advancePC := rfl

theorem exec_uaddlp8 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdTwoRegMisc true true 0#2 2#5 rn rd) s =
      (s.writeVReg128 rd (uaddlp 8 (s.readVReg128 rn))).advancePC := rfl

theorem exec_uaddlp16 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdTwoRegMisc true true 1#2 2#5 rn rd) s =
      (s.writeVReg128 rd (uaddlp 16 (s.readVReg128 rn))).advancePC := rfl

theorem exec_addp4 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 rm 0b10111#5 rn rd) s =
      (s.writeVReg128 rd (addp4 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem exec_tbl2_16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdTbl true rm 1#2 false rn rd) s =
      (s.writeVReg128 rd (tblN 16 1 s.readVReg128 rn (s.readVReg128 rm))).advancePC := rfl

theorem exec_tbl2_8 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdTbl false rm 1#2 false rn rd) s =
      (s.writeVReg128 rd (tblN 8 1 s.readVReg128 rn (s.readVReg128 rm))).advancePC := rfl

/-- A register-only vector instruction at `base + k`. -/
theorem step_vreg_at {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {inst : Instr} {rd : BitVec 5} {val : BitVec 128}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some inst)
    (hinst : ∀ svc, execInstWithSvc svc inst s = (s.writeVReg128 rd val).advancePC)
    (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd val).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  exact SimdJson.Proofs.NeonSteps.step_neon_vreg hpc hrun hfetch hinst
    (by rw [BitVec.add_assoc]) hnext

end SimdJson.Stage2.NumMant
