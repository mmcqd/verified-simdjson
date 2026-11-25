import Std.Tactic.BVDecide
import ProofLib.SepLogic.WP.StepsSimd
import SimdJson.Spec.Stage1
import SimdJson.Proofs.Stage1Math
import SimdJson.Proofs.SmokeTest

/-!
# NEON Step Lemmas and Lane-wise Algebra

Reusable `SepWP` step lemmas (`Arm64` + `ProofLib`) and lane-wise algebraic characterisations
for every NEON instruction used by `asm/stage1_block.S` and `asm/stage1.S`.
-/

namespace SimdJson.Proofs.NeonSteps

open Arm64 SimdJson.Spec SimdJson.Proofs.Stage1Math

/-! ## Part 1: Lane extractors and extensionality -/

/-- Byte lane `i` of a 128-bit vector (`v.b[i]`). -/
def lane8 (v : BitVec 128) (i : Fin 16) : BitVec 8 := (v >>> (i.val * 8)).truncate 8

/-- Word lane `i` of a 128-bit vector (`v.s[i]`). -/
def lane32 (v : BitVec 128) (i : Fin 4) : BitVec 32 := (v >>> (i.val * 32)).truncate 32

/-- Doubleword lane `i` of a 128-bit vector (`v.d[i]`). -/
def lane64 (v : BitVec 128) (i : Fin 2) : BitVec 64 := (v >>> (i.val * 64)).truncate 64

/-- Case-split a `Fin 16` into its 16 literal values. -/
local macro "fin16_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
             rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h))

/-- Case-split a `Fin 4` into its 4 literal values. -/
local macro "fin4_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
             rcases hcases with h | h | h | h <;> subst h))

/-- Case-split a `Fin 2` into its 2 literal values. -/
local macro "fin2_cases " i:ident : tactic =>
  `(tactic| (rcases $i:ident with ⟨k, hk⟩
             have hcases : k = 0 ∨ k = 1 := by omega
             rcases hcases with h | h <;> subst h))

theorem eq_of_lane8_eq {a b : BitVec 128} (h : ∀ i, lane8 a i = lane8 b i) : a = b := by
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩
  have h4 := h ⟨4, by decide⟩
  have h5 := h ⟨5, by decide⟩
  have h6 := h ⟨6, by decide⟩
  have h7 := h ⟨7, by decide⟩
  have h8 := h ⟨8, by decide⟩
  have h9 := h ⟨9, by decide⟩
  have h10 := h ⟨10, by decide⟩
  have h11 := h ⟨11, by decide⟩
  have h12 := h ⟨12, by decide⟩
  have h13 := h ⟨13, by decide⟩
  have h14 := h ⟨14, by decide⟩
  have h15 := h ⟨15, by decide⟩
  simp only [lane8, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  bv_decide

theorem eq_of_lane32_eq {a b : BitVec 128} (h : ∀ i, lane32 a i = lane32 b i) : a = b := by
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩
  simp only [lane32, Nat.reduceMul] at h0 h1 h2 h3
  bv_decide

theorem eq_of_lane64_eq {a b : BitVec 128} (h : ∀ i, lane64 a i = lane64 b i) : a = b := by
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  simp only [lane64, Nat.reduceMul] at h0 h1
  bv_decide

theorem lane64_zero (v : BitVec 128) : lane64 v 0 = v.truncate 64 := by
  simp [lane64]

theorem lane64_one (v : BitVec 128) : lane64 v 1 = v.extractLsb' 64 64 := by
  simp only [lane64, Fin.val_one, Nat.reduceMul]
  bv_decide

/-- Lanes of `v2 ++ v1` as produced by `LDR Q` / `LDP Q` (`SepWP.step_ldrSimd128`,
    `SepWP.step_ldpSimd128`), where `v1` is the low and `v2` the high doubleword. -/
theorem lane64_append (v2 v1 : BitVec 64) (i : Fin 2) :
    lane64 (v2 ++ v1) i = if i.val = 0 then v1 else v2 := by
  fin2_cases i <;> simp only [lane64, Nat.reduceMul] <;> bv_decide

theorem lane32_append (v2 v1 : BitVec 64) (i : Fin 4) :
    lane32 (v2 ++ v1) i =
      if i.val < 2 then (v1 >>> (i.val * 32)).truncate 32
      else (v2 >>> ((i.val - 2) * 32)).truncate 32 := by
  fin4_cases i <;> simp only [lane32, Nat.reduceMul, Nat.reduceSub, Nat.reduceLT, ite_true,
    ite_false] <;> bv_decide

theorem lane8_append (v2 v1 : BitVec 64) (i : Fin 16) :
    lane8 (v2 ++ v1) i =
      if i.val < 8 then (v1 >>> (i.val * 8)).truncate 8
      else (v2 >>> ((i.val - 8) * 8)).truncate 8 := by
  fin16_cases i <;> simp only [lane8, Nat.reduceMul, Nat.reduceSub, Nat.reduceLT, ite_true,
    ite_false] <;> bv_decide

/-- `lane64` in terms of `lane8` is recovered from the 8 byte lanes. -/
theorem lane8_eq_lane64 (v : BitVec 128) (i : Fin 16) :
    lane8 v i = ((lane64 v ⟨i.val / 8, by omega⟩) >>> (i.val % 8 * 8)).truncate 8 := by
  fin16_cases i <;> simp only [lane8, lane64, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod] <;>
    bv_decide

/-! ## Part 2a: Unfolding the lane loops of `Arm64.execInstWithSvc` -/

/-- Lane packing performed by the `for i in [0:16]` loops of the 16B instructions. -/
def pack16 (t : Nat → BitVec 128) : BitVec 128 :=
  0#128 ||| t 0 <<< (0 * 8) ||| t 1 <<< (1 * 8) ||| t 2 <<< (2 * 8) ||| t 3 <<< (3 * 8) ||| t 4 <<< (4 * 8) ||| t 5 <<< (5 * 8) ||| t 6 <<< (6 * 8) ||| t 7 <<< (7 * 8) ||| t 8 <<< (8 * 8) ||| t 9 <<< (9 * 8) ||| t 10 <<< (10 * 8) ||| t 11 <<< (11 * 8) ||| t 12 <<< (12 * 8) ||| t 13 <<< (13 * 8) ||| t 14 <<< (14 * 8) ||| t 15 <<< (15 * 8)

/-- Lane packing performed by the `for i in [0:8]` loops of the 8B instructions. -/
def pack8 (t : Nat → BitVec 128) : BitVec 128 :=
  0#128 ||| t 0 <<< (0 * 8) ||| t 1 <<< (1 * 8) ||| t 2 <<< (2 * 8) ||| t 3 <<< (3 * 8) ||| t 4 <<< (4 * 8) ||| t 5 <<< (5 * 8) ||| t 6 <<< (6 * 8) ||| t 7 <<< (7 * 8)

/-- Lane packing performed by the `for i in [0:4]` loops of the 4S instructions. -/
def pack4 (t : Nat → BitVec 128) : BitVec 128 :=
  0#128 ||| t 0 <<< (0 * 32) ||| t 1 <<< (1 * 32) ||| t 2 <<< (2 * 32) ||| t 3 <<< (3 * 32)

theorem zipSimdLanes_16b (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 8 vn vm f =
      pack16 (fun i => f ((vn >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128))
        ((vm >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)) &&& ((1#128 <<< 8) - 1#128)) := by
  simp only [zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem zipSimdLanes_4s (vn vm : BitVec 128) (f : BitVec 128 → BitVec 128 → BitVec 128) :
    zipSimdLanes true 32 vn vm f =
      pack4 (fun i => f ((vn >>> (i * 32)) &&& ((1#128 <<< 32) - 1#128))
        ((vm >>> (i * 32)) &&& ((1#128 <<< 32) - 1#128)) &&& ((1#128 <<< 32) - 1#128)) := by
  simp only [zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem mapSimdLanes_16b (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    mapSimdLanes true 8 v f =
      pack16 (fun i => f ((v >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)) &&&
        ((1#128 <<< 8) - 1#128)) := by
  simp only [mapSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem mapSimdLanes_8b (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    mapSimdLanes false 8 v f =
      pack8 (fun i => f ((v >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)) &&&
        ((1#128 <<< 8) - 1#128)) := by
  simp only [mapSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem lane8_pack16 (t : Nat → BitVec 128) (h : ∀ k, k < 16 → t k &&& 0xff#128 = t k)
    (i : Fin 16) : lane8 (pack16 t) i = (t i.val).truncate 8 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h8 := h 8 (by decide)
  have h9 := h 9 (by decide)
  have h10 := h 10 (by decide)
  have h11 := h 11 (by decide)
  have h12 := h 12 (by decide)
  have h13 := h 13 (by decide)
  have h14 := h 14 (by decide)
  have h15 := h 15 (by decide)
  fin16_cases i <;> simp only [lane8, pack16, Nat.reduceMul] <;> bv_decide

theorem lane8_pack8 (t : Nat → BitVec 128) (h : ∀ k, k < 8 → t k &&& 0xff#128 = t k)
    (i : Fin 16) : lane8 (pack8 t) i = if i.val < 8 then (t i.val).truncate 8 else 0#8 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  fin16_cases i <;> simp only [lane8, pack8, Nat.reduceMul, Nat.reduceLT, ite_true, ite_false] <;>
    bv_decide

theorem lane32_pack4 (t : Nat → BitVec 128) (h : ∀ k, k < 4 → t k &&& 0xffffffff#128 = t k)
    (i : Fin 4) : lane32 (pack4 t) i = (t i.val).truncate 32 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  fin4_cases i <;> simp only [lane32, pack4, Nat.reduceMul] <;> bv_decide

theorem shift_mask_eq_lane8 (v : BitVec 128) (i : Fin 16) :
    (v >>> (i.val * 8)) &&& ((1#128 <<< 8) - 1#128) = (lane8 v i).zeroExtend 128 := by
  fin16_cases i <;> simp only [lane8, Nat.reduceMul] <;> bv_decide

theorem shift_mask_eq_lane32 (v : BitVec 128) (i : Fin 4) :
    (v >>> (i.val * 32)) &&& ((1#128 <<< 32) - 1#128) = (lane32 v i).zeroExtend 128 := by
  fin4_cases i <;> simp only [lane32, Nat.reduceMul] <;> bv_decide

/-- Lane `i` of a 16B `zipSimdLanes` is `f` applied to lane `i` of the operands. -/
theorem lane8_zipSimdLanes (f : BitVec 128 → BitVec 128 → BitVec 128) (vn vm : BitVec 128)
    (i : Fin 16) :
    lane8 (zipSimdLanes true 8 vn vm f) i =
      (f ((lane8 vn i).zeroExtend 128) ((lane8 vm i).zeroExtend 128)).truncate 8 := by
  rw [zipSimdLanes_16b, lane8_pack16 _ (by intro k _; bv_decide), shift_mask_eq_lane8,
    shift_mask_eq_lane8]
  bv_decide

/-- Lane `i` of a 4S `zipSimdLanes` is `f` applied to lane `i` of the operands. -/
theorem lane32_zipSimdLanes (f : BitVec 128 → BitVec 128 → BitVec 128) (vn vm : BitVec 128)
    (i : Fin 4) :
    lane32 (zipSimdLanes true 32 vn vm f) i =
      (f ((lane32 vn i).zeroExtend 128) ((lane32 vm i).zeroExtend 128)).truncate 32 := by
  rw [zipSimdLanes_4s, lane32_pack4 _ (by intro k _; bv_decide), shift_mask_eq_lane32,
    shift_mask_eq_lane32]
  bv_decide

/-- Lane `i` of a 16B `mapSimdLanes` is `f` applied to lane `i` of the operand. -/
theorem lane8_mapSimdLanes (f : BitVec 128 → BitVec 128) (v : BitVec 128) (i : Fin 16) :
    lane8 (mapSimdLanes true 8 v f) i = (f ((lane8 v i).zeroExtend 128)).truncate 8 := by
  rw [mapSimdLanes_16b, lane8_pack16 _ (by intro k _; bv_decide), shift_mask_eq_lane8]
  bv_decide

theorem shift_and_ff_eq_lane8 (v : BitVec 128) (i : Fin 16) :
    (v >>> (i.val * 8)) &&& 0xff#128 = (lane8 v i).zeroExtend 128 :=
  shift_mask_eq_lane8 v i

/-! ## Part 2b: Generic `SepWP` steps for register-only NEON instructions -/

section Steps

open ProofLib

/-- Generic step for an instruction whose only effect is `writeVReg128 rd val` + `advancePC`. -/
theorem step_neon_vreg {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {inst : Instr} {rd : BitVec 5} {val : BitVec 128}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some inst)
    (hinst : ∀ svc, execInstWithSvc svc inst s = (s.writeVReg128 rd val).advancePC)
    (hexec : (s.writeVReg128 rd val).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hpc
  subst hexec
  have hs : s.setPC s.pc = s := by cases s; rfl
  refine SepWP.step_pure rfl hrun hfetch ?_ ?_ hnext
  · rw [hs]
    exact hinst _
  · rfl

/-- Generic step for an instruction whose only effect is `writeReg64 r val` + `advancePC`. -/
theorem step_neon_greg {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {inst : Instr} {r : Reg} {val : BitVec 64}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some inst)
    (hinst : ∀ svc, execInstWithSvc svc inst s = (s.writeReg64 r val).advancePC)
    (hexec : (s.writeReg64 r val).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hpc
  subst hexec
  have hs : s.setPC s.pc = s := by cases s; rfl
  refine SepWP.step_pure rfl hrun hfetch ?_ ?_ hnext
  · rw [hs]
    exact hinst _
  · rfl

end Steps

/-! ## Part 2c: Result functions of the NEON instructions -/

/-- `movi.16b`: every byte lane is `b`. -/
def splat8 (b : BitVec 8) : BitVec 128 :=
  (b ++ b ++ b ++ b ++ b ++ b ++ b ++ b : BitVec 64) ++ (b ++ b ++ b ++ b ++ b ++ b ++ b ++ b : BitVec 64)

/-- `movi.4s`: every word lane is `w`. -/
def splat32 (w : BitVec 32) : BitVec 128 :=
  (w ++ w : BitVec 64) ++ (w ++ w : BitVec 64)

/-- `ins v.b[15], w`: replace byte lane 15 by `b`. -/
def setLane8_15 (old : BitVec 128) (b : BitVec 8) : BitVec 128 :=
  (old &&& ~~~(0xff#128 <<< 120)) ||| (b.zeroExtend 128 <<< 120)

/-- `cmeq.16b`. -/
def cmeq16 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true 8 vn vm (fun a b => if a == b then ((1#128 <<< 8) - 1#128) else 0#128)

/-- `cmtst.16b`. -/
def cmtst16 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true 8 vn vm (fun a b => if (a &&& b) != 0#128 then ((1#128 <<< 8) - 1#128) else 0#128)

/-- `cmhi.16b` (unsigned `vn > vm`). -/
def cmhi16 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true 8 vn vm (fun a b => if BitVec.ult b a then ((1#128 <<< 8) - 1#128) else 0#128)

/-- `add.16b`. -/
def add16 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true 8 vn vm (fun a b => a + b)

/-- `add.4s`. -/
def add4s (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true 32 vn vm (fun a b => a + b)

/-- `ushr.16b v, v, #4`. -/
def ushr16_4 (vn : BitVec 128) : BitVec 128 :=
  mapSimdLanes true 8 vn (fun lane => lane >>> 4)

/-- `cnt.8b`. -/
def cnt8 (vn : BitVec 128) : BitVec 128 :=
  mapSimdLanes false 8 vn (fun a => BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i)))

/-- `addp.16b`: lane `i` is the sum of pair `i` of the concatenation `vm:vn`. -/
def addp16 (vn vm : BitVec 128) : BitVec 128 :=
  pack16 (fun i =>
    (getSimdLane (if i < 8 then vn else vm) 8 (2 * (if i < 8 then i else i - 8)) +
      getSimdLane (if i < 8 then vn else vm) 8 (2 * (if i < 8 then i else i - 8) + 1)) &&& ((1#128 <<< 8) - 1#128))

/-- One table byte of `tbl.16b` with a single table register: out-of-range indices give `0`. -/
def tblLane (vn : BitVec 128) (idx : Nat) : BitVec 128 :=
  if idx < 16 then (vn >>> (idx * 8)) &&& 0xff#128 else 0#128

/-- `tbl.16b vd, {vn}, vm`. -/
def tbl16 (vn vm : BitVec 128) : BitVec 128 :=
  pack16 (fun i => tblLane vn ((vm >>> (i * 8)) &&& 0xff#128).toNat)

/-- `ext.16b vd, vn, vm, #imm4`. -/
def ext16 (vn vm : BitVec 128) (imm4 : BitVec 4) : BitVec 128 :=
  ((vm ++ vn : BitVec 256) >>> (imm4.toNat * 8)).truncate 128

/-- Loop of `addp.16b` exactly as written in `Arm64.execInstWithSvc`. -/
private def addpRaw (vn vm : BitVec 128) : BitVec 128 :=
  let pairLane (i : Nat) : BitVec 128 :=
    let src := if i < 8 then vn else vm
    let j := if i < 8 then i else i - 8
    (getSimdLane src 8 (2 * j) + getSimdLane src 8 (2 * j + 1)) &&& ((1#128 <<< 8) - 1#128)
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:16] do
      acc := acc ||| (pairLane i <<< (i * 8))
    return acc

private theorem addpRaw_eq (vn vm : BitVec 128) : addpRaw vn vm = addp16 vn vm := by
  simp only [addpRaw, Std.Legacy.Range.forIn_eq_forIn_range']; rfl

/-- Loop of `tbl.16b` exactly as written in `Arm64.execInstWithSvc`. -/
private def tblRaw (tb : Nat → BitVec 128) (idxV : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:16] do
      let idx := ((idxV >>> (i * 8)) &&& 0xff#128).toNat
      let b : BitVec 128 := if idx < 16 * 1 then tb idx else 0#128
      acc := acc ||| (b <<< (i * 8))
    return acc

private theorem tblRaw_eq (tb : Nat → BitVec 128) (vn idxV : BitVec 128)
    (h : ∀ k, k < 16 → tb k = (vn >>> (k * 8)) &&& 0xff#128) :
    tblRaw tb idxV = tbl16 vn idxV := by
  have hp : tblRaw tb idxV = pack16 (fun i =>
      if ((idxV >>> (i * 8)) &&& 0xff#128).toNat < 16 * 1
      then tb ((idxV >>> (i * 8)) &&& 0xff#128).toNat else 0#128) := by
    simp only [tblRaw, Std.Legacy.Range.forIn_eq_forIn_range']; rfl
  rw [hp]
  unfold tbl16 tblLane
  congr 1
  funext i
  split
  · rename_i hlt
    rw [h _ hlt]
  · rfl

/-! ## Part 2d: `execInstWithSvc` characterisations -/

private theorem dup2d_val (x : BitVec 64) :
    mapSimdLanes true 64 0#128 (fun _ => (x.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)) =
      x ++ x := by
  rw [ProofLib.mapSimdLanes_true_64]
  simp only [ProofLib.mapLanes, ProofLib.laneMask, Nat.reduceMul]
  bv_decide

private theorem dup4s_val (x : BitVec 64) :
    mapSimdLanes true 32 0#128 (fun _ => (x.zeroExtend 128) &&& ((1#128 <<< 32) - 1#128)) =
      splat32 (x.truncate 32) := by
  rw [ProofLib.mapSimdLanes_true_32]
  simp only [ProofLib.mapLanes, ProofLib.laneMask, splat32, Nat.reduceMul]
  bv_decide

private theorem insD1_val (old : BitVec 128) (x : BitVec 64) :
    (old &&& ~~~(((1#128 <<< 64) - 1#128) <<< (1 * 64))) |||
      (((x.zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)) <<< (1 * 64)) = x ++ lane64 old 0 := by
  have h0 : ((0 : Fin 2) : Nat) = 0 := rfl
  simp only [lane64, h0, Nat.reduceMul]
  bv_decide

private theorem insB15_val (old : BitVec 128) (x : BitVec 64) :
    (old &&& ~~~(((1#128 <<< 8) - 1#128) <<< (15 * 8))) |||
      (((x.zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)) <<< (15 * 8)) =
        setLane8_15 old (x.truncate 8) := by
  simp only [setLane8_15, Nat.reduceMul]
  bv_decide

private theorem umovD1_val (v : BitVec 128) : (getSimdLane v 64 1).truncate 64 = lane64 v 1 := by
  have h1 : ((1 : Fin 2) : Nat) = 1 := rfl
  simp only [getSimdLane, lane64, h1, Nat.reduceMul]
  bv_decide

private theorem umovB15_val (v : BitVec 128) :
    (((getSimdLane v 8 15).truncate 64).truncate 32).zeroExtend 64 = (lane8 v 15).zeroExtend 64 := by
  have h1 : ((15 : Fin 16) : Nat) = 15 := rfl
  simp only [getSimdLane, lane8, h1, Nat.reduceMul]
  bv_decide

private theorem umovS3_val (v : BitVec 128) :
    (((getSimdLane v 32 3).truncate 64).truncate 32).zeroExtend 64 = (lane32 v 3).zeroExtend 64 := by
  have h1 : ((3 : Fin 4) : Nat) = 3 := rfl
  simp only [getSimdLane, lane32, h1, Nat.reduceMul]
  bv_decide

/-- `movi.16b vd, #imm8`. -/
theorem exec_movi16b (svc : State → State) (immb : BitVec 3) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdImmShift true false 0#4 immb 0b11100#5 rn rd) s =
      (s.writeVReg128 rd (splat8 (immb ++ rn))).advancePC := rfl

/-- `movi.4s vd, #imm8`. -/
theorem exec_movi4s (svc : State → State) (immb : BitVec 3) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdImmShift true false 0#4 immb 0b00000#5 rn rd) s =
      (s.writeVReg128 rd (splat32 ((immb ++ rn).zeroExtend 32))).advancePC := by
  have h : execInstWithSvc svc (.simdImmShift true false 0#4 immb 0b00000#5 rn rd) s =
      (s.writeVReg128 rd (splat32 (((immb ++ rn).zeroExtend 32) <<< 0))).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeVReg128 rd v).advancePC) (by rw [BitVec.shiftLeft_zero])

/-- `movi dd, #0xffffffffffffffff`. -/
theorem exec_moviD_ones (svc : State → State) (rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdImmShift false true 0#4 7#3 0b11100#5 31#5 rd) s =
      (s.writeVReg128 rd ((0xffffffffffffffff#64).zeroExtend 128)).advancePC := rfl

/-- `dup.2d vd, xn`. -/
theorem exec_dup2d (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdInsDup true false 0b01000#5 0b0001#4 rn rd) s =
      (s.writeVReg128 rd (s.readReg64 (Reg.fromZRBits rn) ++ s.readReg64 (Reg.fromZRBits rn))).advancePC := by
  have h : execInstWithSvc svc (.simdInsDup true false 0b01000#5 0b0001#4 rn rd) s =
      (s.writeVReg128 rd (mapSimdLanes true 64 0#128 (fun _ => ((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeVReg128 rd v).advancePC) (dup2d_val _)

/-- `dup.4s vd, wn`. -/
theorem exec_dup4s (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdInsDup true false 0b00100#5 0b0001#4 rn rd) s =
      (s.writeVReg128 rd (splat32 ((s.readReg64 (Reg.fromZRBits rn)).truncate 32))).advancePC := by
  have h : execInstWithSvc svc (.simdInsDup true false 0b00100#5 0b0001#4 rn rd) s =
      (s.writeVReg128 rd (mapSimdLanes true 32 0#128 (fun _ => ((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128) &&& ((1#128 <<< 32) - 1#128)))).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeVReg128 rd v).advancePC) (dup4s_val _)

/-- `ins vd.d[1], xn`. -/
theorem exec_insD1 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdInsDup true false 0b11000#5 0b0011#4 rn rd) s =
      (s.writeVReg128 rd (s.readReg64 (Reg.fromZRBits rn) ++ lane64 (s.readVReg128 rd) 0)).advancePC := by
  have h : execInstWithSvc svc (.simdInsDup true false 0b11000#5 0b0011#4 rn rd) s =
      (s.writeVReg128 rd (((s.readVReg128 rd) &&& ~~~(((1#128 <<< 64) - 1#128) <<< (1 * 64))) ||| ((((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)) <<< (1 * 64)))).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeVReg128 rd v).advancePC) (insD1_val _ _)

/-- `ins vd.b[15], wn`. -/
theorem exec_insB15 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdInsDup true false 0b11111#5 0b0011#4 rn rd) s =
      (s.writeVReg128 rd (setLane8_15 (s.readVReg128 rd) ((s.readReg64 (Reg.fromZRBits rn)).truncate 8))).advancePC := by
  have h : execInstWithSvc svc (.simdInsDup true false 0b11111#5 0b0011#4 rn rd) s =
      (s.writeVReg128 rd (((s.readVReg128 rd) &&& ~~~(((1#128 <<< 8) - 1#128) <<< (15 * 8))) ||| ((((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128) &&& ((1#128 <<< 8) - 1#128)) <<< (15 * 8)))).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeVReg128 rd v).advancePC) (insB15_val _ _)

/-- `fmov dd, xn`. -/
theorem exec_fmovDX (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.fmovGprVec true 1#2 0#2 7#3 rn rd) s =
      (s.writeVReg128 rd ((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128)).advancePC := rfl

/-- `fmov xd, dn`. -/
theorem exec_fmovXD (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.fmovGprVec true 1#2 0#2 6#3 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) (lane64 (s.readVReg128 rn) 0)).advancePC := by
  have h : execInstWithSvc svc (.fmovGprVec true 1#2 0#2 6#3 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) ((s.readVReg128 rn).truncate 64)).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeReg64 (Reg.fromZRBits rd) v).advancePC) ((lane64_zero _).symm)

/-- `fmov wd, sn`. -/
theorem exec_fmovWS (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.fmovGprVec false 0#2 0#2 6#3 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) ((lane32 (s.readVReg128 rn) 0).zeroExtend 64)).advancePC := rfl

/-- `umov xd, vn.d[1]`. -/
theorem exec_umovD1 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdInsDup true false 0b11000#5 0b0111#4 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) (lane64 (s.readVReg128 rn) 1)).advancePC := by
  have h : execInstWithSvc svc (.simdInsDup true false 0b11000#5 0b0111#4 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) ((getSimdLane (s.readVReg128 rn) 64 1).truncate 64)).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeReg64 (Reg.fromZRBits rd) v).advancePC) (umovD1_val _)

/-- `umov wd, vn.b[15]`. -/
theorem exec_umovB15 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdInsDup false false 0b11111#5 0b0111#4 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) ((lane8 (s.readVReg128 rn) 15).zeroExtend 64)).advancePC := by
  have h : execInstWithSvc svc (.simdInsDup false false 0b11111#5 0b0111#4 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) ((((getSimdLane (s.readVReg128 rn) 8 15).truncate 64).truncate 32).zeroExtend 64)).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeReg64 (Reg.fromZRBits rd) v).advancePC) (umovB15_val _)

/-- `umov wd, vn.s[3]`. -/
theorem exec_umovS3 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdInsDup false false 0b11100#5 0b0111#4 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) ((lane32 (s.readVReg128 rn) 3).zeroExtend 64)).advancePC := by
  have h : execInstWithSvc svc (.simdInsDup false false 0b11100#5 0b0111#4 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) ((((getSimdLane (s.readVReg128 rn) 32 3).truncate 64).truncate 32).zeroExtend 64)).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeReg64 (Reg.fromZRBits rd) v).advancePC) (umovS3_val _)

/-- `and.16b vd, vn, vm`. -/
theorem exec_and16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 0#2 rm 0b00011#5 rn rd) s =
      (s.writeVReg128 rd (s.readVReg128 rn &&& s.readVReg128 rm)).advancePC := rfl

/-- `orr.16b vd, vn, vm`. -/
theorem exec_orr16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 rm 0b00011#5 rn rd) s =
      (s.writeVReg128 rd (s.readVReg128 rn ||| s.readVReg128 rm)).advancePC := rfl

/-- `cmeq.16b vd, vn, vm`. -/
theorem exec_cmeq16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 rm 0b10001#5 rn rd) s =
      (s.writeVReg128 rd (cmeq16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

/-- `cmtst.16b vd, vn, vm`. -/
theorem exec_cmtst16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 0#2 rm 0b10001#5 rn rd) s =
      (s.writeVReg128 rd (cmtst16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

/-- `cmhi.16b vd, vn, vm`. -/
theorem exec_cmhi16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 rm 0b00110#5 rn rd) s =
      (s.writeVReg128 rd (cmhi16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

/-- `add.16b vd, vn, vm`. -/
theorem exec_add16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 0#2 rm 0b10000#5 rn rd) s =
      (s.writeVReg128 rd (add16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

/-- `add.4s vd, vn, vm`. -/
theorem exec_add4s (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 2#2 rm 0b10000#5 rn rd) s =
      (s.writeVReg128 rd (add4s (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

/-- `addp.16b vd, vn, vm`. -/
theorem exec_addp16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true false 0#2 rm 0b10111#5 rn rd) s =
      (s.writeVReg128 rd (addp16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  have h : execInstWithSvc svc (.simdThreeSame true false 0#2 rm 0b10111#5 rn rd) s =
      (s.writeVReg128 rd (addpRaw (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeVReg128 rd v).advancePC) (addpRaw_eq _ _)

/-- `ushr.16b vd, vn, #4`. -/
theorem exec_ushr16_4 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdImmShift true true 0b0001#4 0b100#3 0b00000#5 rn rd) s =
      (s.writeVReg128 rd (ushr16_4 (s.readVReg128 rn))).advancePC := rfl

/-- `tbl.16b vd, {vn}, vm`. -/
theorem exec_tbl16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdTbl true rm 0#2 false rn rd) s =
      (s.writeVReg128 rd (tbl16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  have h : execInstWithSvc svc (.simdTbl true rm 0#2 false rn rd) s =
      (s.writeVReg128 rd (tblRaw (fun i => ((s.readVReg128 (rn + BitVec.ofNat 5 (i / 16))) >>> ((i % 16) * 8)) &&& 0xff#128) (s.readVReg128 rm))).advancePC := rfl
  rw [h]
  exact congrArg (fun v => (s.writeVReg128 rd v).advancePC) (tblRaw_eq _ _ _ (by intro k hk; simp [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]))

/-- `ext.16b vd, vn, vm, #imm4`. -/
theorem exec_ext16 (svc : State → State) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdExt true rm imm4 rn rd) s =
      (s.writeVReg128 rd (ext16 (s.readVReg128 rn) (s.readVReg128 rm) imm4)).advancePC := rfl

/-- `cnt.8b vd, vn`. -/
theorem exec_cnt8 (svc : State → State) (rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdTwoRegMisc false false 0#2 0b00101#5 rn rd) s =
      (s.writeVReg128 rd (cnt8 (s.readVReg128 rn))).advancePC := rfl

/-- `pmull.1q vd, vn, vm`. -/
theorem exec_pmull1q (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdPmull false true rm rn rd) s =
      (s.writeVReg128 rd (evalPmull false true (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

/-! ## Part 2e: `SepWP` step rules, one per NEON instruction -/

section InstSteps

open ProofLib

/-- `SepWP` step for `movi.16b vd, #imm8`. -/
theorem step_movi16b {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {immb : BitVec 3} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdImmShift true false 0#4 immb 0b11100#5 rn rd))
    (hexec : (s.writeVReg128 rd (splat8 (immb ++ rn))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_movi16b svc immb rn rd s) hexec hnext

/-- `SepWP` step for `movi.4s vd, #imm8`. -/
theorem step_movi4s {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {immb : BitVec 3} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdImmShift true false 0#4 immb 0b00000#5 rn rd))
    (hexec : (s.writeVReg128 rd (splat32 ((immb ++ rn).zeroExtend 32))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_movi4s svc immb rn rd s) hexec hnext

/-- `SepWP` step for `movi dd, #0xffffffffffffffff`. -/
theorem step_moviD_ones {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdImmShift false true 0#4 7#3 0b11100#5 31#5 rd))
    (hexec : (s.writeVReg128 rd ((0xffffffffffffffff#64).zeroExtend 128)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_moviD_ones svc rd s) hexec hnext

/-- `SepWP` step for `dup.2d vd, xn`. -/
theorem step_dup2d {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup true false 0b01000#5 0b0001#4 rn rd))
    (hexec : (s.writeVReg128 rd (s.readReg64 (Reg.fromZRBits rn) ++ s.readReg64 (Reg.fromZRBits rn))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_dup2d svc rn rd s) hexec hnext

/-- `SepWP` step for `dup.4s vd, wn`. -/
theorem step_dup4s {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup true false 0b00100#5 0b0001#4 rn rd))
    (hexec : (s.writeVReg128 rd (splat32 ((s.readReg64 (Reg.fromZRBits rn)).truncate 32))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_dup4s svc rn rd s) hexec hnext

/-- `SepWP` step for `ins vd.d[1], xn`. -/
theorem step_insD1 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup true false 0b11000#5 0b0011#4 rn rd))
    (hexec : (s.writeVReg128 rd (s.readReg64 (Reg.fromZRBits rn) ++ lane64 (s.readVReg128 rd) 0)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_insD1 svc rn rd s) hexec hnext

/-- `SepWP` step for `ins vd.b[15], wn`. -/
theorem step_insB15 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup true false 0b11111#5 0b0011#4 rn rd))
    (hexec : (s.writeVReg128 rd (setLane8_15 (s.readVReg128 rd) ((s.readReg64 (Reg.fromZRBits rn)).truncate 8))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_insB15 svc rn rd s) hexec hnext

/-- `SepWP` step for `fmov dd, xn`. -/
theorem step_fmovDX {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec true 1#2 0#2 7#3 rn rd))
    (hexec : (s.writeVReg128 rd ((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_fmovDX svc rn rd s) hexec hnext

/-- `SepWP` step for `fmov xd, dn`. -/
theorem step_fmovXD {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec true 1#2 0#2 6#3 rn rd))
    (hexec : (s.writeReg64 (Reg.fromZRBits rd) (lane64 (s.readVReg128 rn) 0)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_greg hpc hrun hfetch (fun svc => exec_fmovXD svc rn rd s) hexec hnext

/-- `SepWP` step for `fmov wd, sn`. -/
theorem step_fmovWS {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec false 0#2 0#2 6#3 rn rd))
    (hexec : (s.writeReg64 (Reg.fromZRBits rd) ((lane32 (s.readVReg128 rn) 0).zeroExtend 64)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_greg hpc hrun hfetch (fun svc => exec_fmovWS svc rn rd s) hexec hnext

/-- `SepWP` step for `umov xd, vn.d[1]`. -/
theorem step_umovD1 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup true false 0b11000#5 0b0111#4 rn rd))
    (hexec : (s.writeReg64 (Reg.fromZRBits rd) (lane64 (s.readVReg128 rn) 1)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_greg hpc hrun hfetch (fun svc => exec_umovD1 svc rn rd s) hexec hnext

/-- `SepWP` step for `umov wd, vn.b[15]`. -/
theorem step_umovB15 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup false false 0b11111#5 0b0111#4 rn rd))
    (hexec : (s.writeReg64 (Reg.fromZRBits rd) ((lane8 (s.readVReg128 rn) 15).zeroExtend 64)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_greg hpc hrun hfetch (fun svc => exec_umovB15 svc rn rd s) hexec hnext

/-- `SepWP` step for `umov wd, vn.s[3]`. -/
theorem step_umovS3 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup false false 0b11100#5 0b0111#4 rn rd))
    (hexec : (s.writeReg64 (Reg.fromZRBits rd) ((lane32 (s.readVReg128 rn) 3).zeroExtend 64)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_greg hpc hrun hfetch (fun svc => exec_umovS3 svc rn rd s) hexec hnext

/-- `SepWP` step for `and.16b vd, vn, vm`. -/
theorem step_and16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 0#2 rm 0b00011#5 rn rd))
    (hexec : (s.writeVReg128 rd (s.readVReg128 rn &&& s.readVReg128 rm)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_and16 svc rm rn rd s) hexec hnext

/-- `SepWP` step for `orr.16b vd, vn, vm`. -/
theorem step_orr16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 2#2 rm 0b00011#5 rn rd))
    (hexec : (s.writeVReg128 rd (s.readVReg128 rn ||| s.readVReg128 rm)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_orr16 svc rm rn rd s) hexec hnext

/-- `SepWP` step for `cmeq.16b vd, vn, vm`. -/
theorem step_cmeq16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true true 0#2 rm 0b10001#5 rn rd))
    (hexec : (s.writeVReg128 rd (cmeq16 (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_cmeq16 svc rm rn rd s) hexec hnext

/-- `SepWP` step for `cmtst.16b vd, vn, vm`. -/
theorem step_cmtst16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 0#2 rm 0b10001#5 rn rd))
    (hexec : (s.writeVReg128 rd (cmtst16 (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_cmtst16 svc rm rn rd s) hexec hnext

/-- `SepWP` step for `cmhi.16b vd, vn, vm`. -/
theorem step_cmhi16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true true 0#2 rm 0b00110#5 rn rd))
    (hexec : (s.writeVReg128 rd (cmhi16 (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_cmhi16 svc rm rn rd s) hexec hnext

/-- `SepWP` step for `add.16b vd, vn, vm`. -/
theorem step_add16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 0#2 rm 0b10000#5 rn rd))
    (hexec : (s.writeVReg128 rd (add16 (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_add16 svc rm rn rd s) hexec hnext

/-- `SepWP` step for `add.4s vd, vn, vm`. -/
theorem step_add4s {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 2#2 rm 0b10000#5 rn rd))
    (hexec : (s.writeVReg128 rd (add4s (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_add4s svc rm rn rd s) hexec hnext

/-- `SepWP` step for `addp.16b vd, vn, vm`. -/
theorem step_addp16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 0#2 rm 0b10111#5 rn rd))
    (hexec : (s.writeVReg128 rd (addp16 (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_addp16 svc rm rn rd s) hexec hnext

/-- `SepWP` step for `ushr.16b vd, vn, #4`. -/
theorem step_ushr16_4 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdImmShift true true 0b0001#4 0b100#3 0b00000#5 rn rd))
    (hexec : (s.writeVReg128 rd (ushr16_4 (s.readVReg128 rn))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_ushr16_4 svc rn rd s) hexec hnext

/-- `SepWP` step for `tbl.16b vd, {vn}, vm`. -/
theorem step_tbl16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdTbl true rm 0#2 false rn rd))
    (hexec : (s.writeVReg128 rd (tbl16 (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_tbl16 svc rm rn rd s) hexec hnext

/-- `SepWP` step for `ext.16b vd, vn, vm, #imm4`. -/
theorem step_ext16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdExt true rm imm4 rn rd))
    (hexec : (s.writeVReg128 rd (ext16 (s.readVReg128 rn) (s.readVReg128 rm) imm4)).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_ext16 svc rm imm4 rn rd s) hexec hnext

/-- `SepWP` step for `cnt.8b vd, vn`. -/
theorem step_cnt8 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdTwoRegMisc false false 0#2 0b00101#5 rn rd))
    (hexec : (s.writeVReg128 rd (cnt8 (s.readVReg128 rn))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_cnt8 svc rn rd s) hexec hnext

/-- `SepWP` step for `pmull.1q vd, vn, vm`. -/
theorem step_pmull1q {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc)
    (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdPmull false true rm rn rd))
    (hexec : (s.writeVReg128 rd (evalPmull false true (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  step_neon_vreg hpc hrun hfetch (fun svc => exec_pmull1q svc rm rn rd s) hexec hnext

end InstSteps

/-! ## Part 2f: Lane-wise evaluation lemmas -/

theorem lane8_splat8 (b : BitVec 8) (i : Fin 16) : lane8 (splat8 b) i = b := by
  fin16_cases i <;> simp only [lane8, splat8, Nat.reduceMul] <;> bv_decide

theorem lane32_splat32 (w : BitVec 32) (i : Fin 4) : lane32 (splat32 w) i = w := by
  fin4_cases i <;> simp only [lane32, splat32, Nat.reduceMul] <;> bv_decide

theorem lane64_append_self (x : BitVec 64) (i : Fin 2) : lane64 (x ++ x) i = x := by
  rw [lane64_append]; split <;> rfl

theorem lane64_zeroExtend (x : BitVec 64) (i : Fin 2) :
    lane64 (x.zeroExtend 128) i = if i.val = 0 then x else 0#64 := by
  fin2_cases i <;> simp only [lane64, Nat.reduceMul] <;> bv_decide

theorem lane8_setLane8_15 (old : BitVec 128) (b : BitVec 8) (i : Fin 16) :
    lane8 (setLane8_15 old b) i = if i.val = 15 then b else lane8 old i := by
  fin16_cases i <;> simp only [lane8, setLane8_15, Nat.reduceMul] <;> bv_decide

theorem lane8_and (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (vn &&& vm) i = lane8 vn i &&& lane8 vm i := by
  fin16_cases i <;> simp only [lane8, Nat.reduceMul] <;> bv_decide

theorem lane8_or (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (vn ||| vm) i = lane8 vn i ||| lane8 vm i := by
  fin16_cases i <;> simp only [lane8, Nat.reduceMul] <;> bv_decide

theorem lane64_and (vn vm : BitVec 128) (i : Fin 2) :
    lane64 (vn &&& vm) i = lane64 vn i &&& lane64 vm i := by
  fin2_cases i <;> simp only [lane64, Nat.reduceMul] <;> bv_decide

theorem lane64_or (vn vm : BitVec 128) (i : Fin 2) :
    lane64 (vn ||| vm) i = lane64 vn i ||| lane64 vm i := by
  fin2_cases i <;> simp only [lane64, Nat.reduceMul] <;> bv_decide

theorem lane8_cmeq16 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (cmeq16 vn vm) i = if lane8 vn i == lane8 vm i then 0xff#8 else 0#8 := by
  rw [cmeq16, lane8_zipSimdLanes]
  generalize lane8 vn i = x
  generalize lane8 vm i = y
  bv_decide

theorem lane8_cmtst16 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (cmtst16 vn vm) i = if (lane8 vn i &&& lane8 vm i) != 0#8 then 0xff#8 else 0#8 := by
  rw [cmtst16, lane8_zipSimdLanes]
  generalize lane8 vn i = x
  generalize lane8 vm i = y
  bv_decide

theorem lane8_cmhi16 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (cmhi16 vn vm) i = if BitVec.ult (lane8 vm i) (lane8 vn i) then 0xff#8 else 0#8 := by
  rw [cmhi16, lane8_zipSimdLanes]
  generalize lane8 vn i = x
  generalize lane8 vm i = y
  bv_decide

theorem lane8_add16 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (add16 vn vm) i = lane8 vn i + lane8 vm i := by
  rw [add16, lane8_zipSimdLanes]
  generalize lane8 vn i = x
  generalize lane8 vm i = y
  bv_decide

theorem lane32_add4s (vn vm : BitVec 128) (i : Fin 4) :
    lane32 (add4s vn vm) i = lane32 vn i + lane32 vm i := by
  rw [add4s, lane32_zipSimdLanes]
  generalize lane32 vn i = x
  generalize lane32 vm i = y
  bv_decide

theorem lane8_ushr16_4 (vn : BitVec 128) (i : Fin 16) :
    lane8 (ushr16_4 vn) i = lane8 vn i >>> 4 := by
  rw [ushr16_4, lane8_mapSimdLanes]
  generalize lane8 vn i = x
  bv_decide

theorem lane8_addp16 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (addp16 vn vm) i =
      if h : i.val < 8 then
        lane8 vn ⟨2 * i.val, by omega⟩ + lane8 vn ⟨2 * i.val + 1, by omega⟩
      else
        lane8 vm ⟨2 * (i.val - 8), by omega⟩ + lane8 vm ⟨2 * (i.val - 8) + 1, by omega⟩ := by
  fin16_cases i <;>
    simp only [lane8, addp16, pack16, getSimdLane, Nat.reduceMul, Nat.reduceLT, Nat.reduceSub,
      Nat.reduceAdd, ite_true, ite_false, dite_true, dite_false] <;>
    bv_decide

theorem lane8_tbl16 (vn vm : BitVec 128) (i : Fin 16) :
    lane8 (tbl16 vn vm) i =
      if h : (lane8 vm i).toNat < 16 then lane8 vn ⟨(lane8 vm i).toNat, h⟩ else 0#8 := by
  have hmask : ∀ k, k < 16 →
      tblLane vn ((vm >>> (k * 8)) &&& 0xff#128).toNat &&& 0xff#128 =
        tblLane vn ((vm >>> (k * 8)) &&& 0xff#128).toNat := by
    intro k _
    unfold tblLane
    split <;> bv_decide
  have hidx : ((vm >>> (i.val * 8)) &&& 0xff#128).toNat = (lane8 vm i).toNat := by
    rw [shift_and_ff_eq_lane8]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
    have := (lane8 vm i).isLt
    omega
  rw [tbl16, lane8_pack16 _ hmask, hidx]
  unfold tblLane
  split
  · simp only [lane8]
    bv_decide
  · rfl

theorem lane64_pmull_allOnes (vn vm : BitVec 128) (h : lane64 vm 0 = 0xffffffffffffffff#64) :
    lane64 (evalPmull false true vn vm) 0 = prefixXor (lane64 vn 0) := by
  rw [lane64_zero] at h
  rw [lane64_zero, lane64_zero]
  simp only [evalPmull, Bool.false_eq_true, ite_false, ite_true]
  rw [h]
  exact polyMul_allOnes_eq_prefixXor _

theorem lane8_ext16 (vn vm : BitVec 128) (imm4 : BitVec 4) (i : Fin 16) :
    lane8 (ext16 vn vm imm4) i =
      if h : i.val + imm4.toNat < 16 then lane8 vn ⟨i.val + imm4.toNat, h⟩
      else lane8 vm ⟨i.val + imm4.toNat - 16, by have := imm4.isLt; omega⟩ := by
  have hk := imm4.isLt
  have hi := i.isLt
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  split
  · rename_i h
    simp only [lane8, ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    have e : imm4.toNat * 8 + (i.val * 8 + j) = (i.val + imm4.toNat) * 8 + j := by omega
    simp [hj, e, show (i.val + imm4.toNat) * 8 + j < 128 by omega,
      show i.val * 8 + j < 128 by omega]
  · rename_i h
    simp only [lane8, ext16, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    have e : imm4.toNat * 8 + (i.val * 8 + j) - 128 = (i.val + imm4.toNat - 16) * 8 + j := by
      omega
    simp [hj, e, show ¬ (imm4.toNat * 8 + (i.val * 8 + j) < 128) by omega,
      show i.val * 8 + j < 128 by omega]

private theorem cnt_byte (b : BitVec 8) :
    (List.range 8).countP (fun j => (b.zeroExtend 128).getLsbD j) = bytePopcnt b := by
  unfold bytePopcnt bitsOfByte
  rw [List.countP_eq_length_filter]
  congr 1

/-- Low 8 byte lanes of `cnt.8b` are the per-byte population counts. -/
theorem lane8_cnt8 (vn : BitVec 128) (i : Fin 16) (hi : i.val < 8) :
    lane8 (cnt8 vn) i = BitVec.ofNat 8 (bytePopcnt (lane8 vn i)) := by
  have hm : ∀ x : BitVec 128, (x &&& ((1#128 <<< 8) - 1#128)).truncate 8 = x.truncate 8 := by
    intro x; bv_decide
  rw [cnt8, mapSimdLanes_8b, lane8_pack8 _ (by intro k _; bv_decide)]
  simp only [hi, ↓reduceIte]
  rw [shift_mask_eq_lane8, cnt_byte, hm]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem lane64_pack8_one (t : Nat → BitVec 128) (h : ∀ k, k < 8 → t k &&& 0xff#128 = t k) :
    lane64 (pack8 t) 1 = 0#64 := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  have h1 : ((1 : Fin 2) : Nat) = 1 := rfl
  simp only [lane64, pack8, h1, Nat.reduceMul]
  bv_decide

/-- `cnt.8b` zeroes the upper 64 bits of the destination. -/
theorem lane64_cnt8_one (vn : BitVec 128) : lane64 (cnt8 vn) 1 = 0#64 := by
  rw [cnt8, mapSimdLanes_8b, lane64_pack8_one _ (by intro k _; bv_decide)]

/-! ## Part 3: Movemask bulk packing (`and` with `bitMaskVec` + `addp.16b` tree) -/

/-- The per-byte bit-select mask `0x8040201008040201` in both doublewords
    (`dup v24.2d, x9`). -/
def bitMaskVec : BitVec 128 := 0x8040201008040201#64 ++ 0x8040201008040201#64

/-- `addp.16b` written with 8-bit adders. -/
private def addpB (vn vm : BitVec 128) : BitVec 128 :=
  ((vm.extractLsb' 112 8 + vm.extractLsb' 120 8) ++
    (vm.extractLsb' 96 8 + vm.extractLsb' 104 8) ++
    (vm.extractLsb' 80 8 + vm.extractLsb' 88 8) ++
    (vm.extractLsb' 64 8 + vm.extractLsb' 72 8) ++
    (vm.extractLsb' 48 8 + vm.extractLsb' 56 8) ++
    (vm.extractLsb' 32 8 + vm.extractLsb' 40 8) ++
    (vm.extractLsb' 16 8 + vm.extractLsb' 24 8) ++
    (vm.extractLsb' 0 8 + vm.extractLsb' 8 8) ++
    (vn.extractLsb' 112 8 + vn.extractLsb' 120 8) ++
    (vn.extractLsb' 96 8 + vn.extractLsb' 104 8) ++
    (vn.extractLsb' 80 8 + vn.extractLsb' 88 8) ++
    (vn.extractLsb' 64 8 + vn.extractLsb' 72 8) ++
    (vn.extractLsb' 48 8 + vn.extractLsb' 56 8) ++
    (vn.extractLsb' 32 8 + vn.extractLsb' 40 8) ++
    (vn.extractLsb' 16 8 + vn.extractLsb' 24 8) ++
    (vn.extractLsb' 0 8 + vn.extractLsb' 8 8) : BitVec 128)

private theorem addp16_eq_addpB (vn vm : BitVec 128) : addp16 vn vm = addpB vn vm := by
  simp only [addp16, addpB, pack16, getSimdLane, Nat.reduceMul, Nat.reduceLT, Nat.reduceSub,
    Nat.reduceAdd, ite_true, ite_false]
  bv_decide

/-- The 16B vector whose lane `i` is `0xff` iff bit `i` of `w` is set. -/
private def spread16 (w : BitVec 16) : BitVec 128 :=
  ((if w.getLsbD 15 then 0xff#8 else 0#8) ++
    (if w.getLsbD 14 then 0xff#8 else 0#8) ++
    (if w.getLsbD 13 then 0xff#8 else 0#8) ++
    (if w.getLsbD 12 then 0xff#8 else 0#8) ++
    (if w.getLsbD 11 then 0xff#8 else 0#8) ++
    (if w.getLsbD 10 then 0xff#8 else 0#8) ++
    (if w.getLsbD 9 then 0xff#8 else 0#8) ++
    (if w.getLsbD 8 then 0xff#8 else 0#8) ++
    (if w.getLsbD 7 then 0xff#8 else 0#8) ++
    (if w.getLsbD 6 then 0xff#8 else 0#8) ++
    (if w.getLsbD 5 then 0xff#8 else 0#8) ++
    (if w.getLsbD 4 then 0xff#8 else 0#8) ++
    (if w.getLsbD 3 then 0xff#8 else 0#8) ++
    (if w.getLsbD 2 then 0xff#8 else 0#8) ++
    (if w.getLsbD 1 then 0xff#8 else 0#8) ++
    (if w.getLsbD 0 then 0xff#8 else 0#8) : BitVec 128)

private theorem eq_spread16 (a : BitVec 128) (w : BitVec 16)
    (h : ∀ i : Fin 16, lane8 a i = if w.getLsbD i.val then 0xff#8 else 0#8) :
    a = spread16 w := by
  have h0 := h ⟨0, by decide⟩
  have h1 := h ⟨1, by decide⟩
  have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩
  have h4 := h ⟨4, by decide⟩
  have h5 := h ⟨5, by decide⟩
  have h6 := h ⟨6, by decide⟩
  have h7 := h ⟨7, by decide⟩
  have h8 := h ⟨8, by decide⟩
  have h9 := h ⟨9, by decide⟩
  have h10 := h ⟨10, by decide⟩
  have h11 := h ⟨11, by decide⟩
  have h12 := h ⟨12, by decide⟩
  have h13 := h ⟨13, by decide⟩
  have h14 := h ⟨14, by decide⟩
  have h15 := h ⟨15, by decide⟩
  simp only [lane8, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  simp only [spread16]
  bv_decide

private theorem getLsbD_extract_pack (f : Fin 64 → Bool) (o : Nat) (ho : o + 16 ≤ 64)
    (i : Fin 16) :
    ((packBits64 f).extractLsb' o 16).getLsbD i.val = f ⟨o + i.val, by omega⟩ := by
  rw [BitVec.getLsbD_extractLsb', getLsbD_packBits64 f (o + i.val) (by omega)]
  simp [i.isLt]

/-- The first two `addp` levels over four masked compare vectors of one 64-bit predicate. -/
private def quad (F : BitVec 64) : BitVec 128 :=
  addpB
    (addpB (spread16 (F.extractLsb' 0 16) &&& bitMaskVec)
      (spread16 (F.extractLsb' 16 16) &&& bitMaskVec))
    (addpB (spread16 (F.extractLsb' 32 16) &&& bitMaskVec)
      (spread16 (F.extractLsb' 48 16) &&& bitMaskVec))

private theorem movemask_core (F G : BitVec 64) :
    addpB (quad F) (quad G) = G ++ F := by
  simp only [quad, addpB, spread16, bitMaskVec]
  bv_decide

/-- Bulk movemask: 8 `and`s with `bitMaskVec` followed by the 7-instruction `addp.16b` tree
    pack two 64-lane `0xff`/`0x00` compare results into two 64-bit bitmasks. -/
theorem neon_movemask_bulk (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 128) (f g : Fin 64 → Bool)
    (ha0 : ∀ i : Fin 16, lane8 a0 i = if f ⟨i.val, by omega⟩ then 0xff#8 else 0#8)
    (ha1 : ∀ i : Fin 16, lane8 a1 i = if f ⟨16 + i.val, by omega⟩ then 0xff#8 else 0#8)
    (ha2 : ∀ i : Fin 16, lane8 a2 i = if f ⟨32 + i.val, by omega⟩ then 0xff#8 else 0#8)
    (ha3 : ∀ i : Fin 16, lane8 a3 i = if f ⟨48 + i.val, by omega⟩ then 0xff#8 else 0#8)
    (hb0 : ∀ i : Fin 16, lane8 b0 i = if g ⟨i.val, by omega⟩ then 0xff#8 else 0#8)
    (hb1 : ∀ i : Fin 16, lane8 b1 i = if g ⟨16 + i.val, by omega⟩ then 0xff#8 else 0#8)
    (hb2 : ∀ i : Fin 16, lane8 b2 i = if g ⟨32 + i.val, by omega⟩ then 0xff#8 else 0#8)
    (hb3 : ∀ i : Fin 16, lane8 b3 i = if g ⟨48 + i.val, by omega⟩ then 0xff#8 else 0#8) :
    let r := addp16
      (addp16 (addp16 (a0 &&& bitMaskVec) (a1 &&& bitMaskVec))
        (addp16 (a2 &&& bitMaskVec) (a3 &&& bitMaskVec)))
      (addp16 (addp16 (b0 &&& bitMaskVec) (b1 &&& bitMaskVec))
        (addp16 (b2 &&& bitMaskVec) (b3 &&& bitMaskVec)))
    lane64 r 0 = packBits64 f ∧ lane64 r 1 = packBits64 g := by
  have ea0 : a0 = spread16 ((packBits64 f).extractLsb' 0 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack f 0 (by omega) i
    simp only [Nat.zero_add] at hb
    rw [ha0 i, hb]
  have ea1 : a1 = spread16 ((packBits64 f).extractLsb' 16 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack f 16 (by omega) i
    rw [ha1 i, hb]
  have ea2 : a2 = spread16 ((packBits64 f).extractLsb' 32 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack f 32 (by omega) i
    rw [ha2 i, hb]
  have ea3 : a3 = spread16 ((packBits64 f).extractLsb' 48 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack f 48 (by omega) i
    rw [ha3 i, hb]
  have eb0 : b0 = spread16 ((packBits64 g).extractLsb' 0 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack g 0 (by omega) i
    simp only [Nat.zero_add] at hb
    rw [hb0 i, hb]
  have eb1 : b1 = spread16 ((packBits64 g).extractLsb' 16 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack g 16 (by omega) i
    rw [hb1 i, hb]
  have eb2 : b2 = spread16 ((packBits64 g).extractLsb' 32 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack g 32 (by omega) i
    rw [hb2 i, hb]
  have eb3 : b3 = spread16 ((packBits64 g).extractLsb' 48 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack g 48 (by omega) i
    rw [hb3 i, hb]
  intro r
  have hr : r = packBits64 g ++ packBits64 f := by
    simp only [r, addp16_eq_addpB, ea0, ea1, ea2, ea3, eb0, eb1, eb2, eb3]
    exact movemask_core _ _
  rw [hr, lane64_append, lane64_append]
  exact ⟨rfl, rfl⟩

/-- Single movemask: 4 `and`s with `bitMaskVec`, two `addp.16b` levels and a final
    `addp v, v, v` pack one 64-lane `0xff`/`0x00` compare result into a 64-bit bitmask. -/
theorem neon_movemask_single (c0 c1 c2 c3 : BitVec 128) (h : Fin 64 → Bool)
    (hc0 : ∀ i : Fin 16, lane8 c0 i = if h ⟨i.val, by omega⟩ then 0xff#8 else 0#8)
    (hc1 : ∀ i : Fin 16, lane8 c1 i = if h ⟨16 + i.val, by omega⟩ then 0xff#8 else 0#8)
    (hc2 : ∀ i : Fin 16, lane8 c2 i = if h ⟨32 + i.val, by omega⟩ then 0xff#8 else 0#8)
    (hc3 : ∀ i : Fin 16, lane8 c3 i = if h ⟨48 + i.val, by omega⟩ then 0xff#8 else 0#8) :
    let q := addp16 (addp16 (c0 &&& bitMaskVec) (c1 &&& bitMaskVec))
      (addp16 (c2 &&& bitMaskVec) (c3 &&& bitMaskVec))
    lane64 (addp16 q q) 0 = packBits64 h := by
  have ec0 : c0 = spread16 ((packBits64 h).extractLsb' 0 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack h 0 (by omega) i
    simp only [Nat.zero_add] at hb
    rw [hc0 i, hb]
  have ec1 : c1 = spread16 ((packBits64 h).extractLsb' 16 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack h 16 (by omega) i
    rw [hc1 i, hb]
  have ec2 : c2 = spread16 ((packBits64 h).extractLsb' 32 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack h 32 (by omega) i
    rw [hc2 i, hb]
  have ec3 : c3 = spread16 ((packBits64 h).extractLsb' 48 16) := by
    apply eq_spread16
    intro i
    have hb := getLsbD_extract_pack h 48 (by omega) i
    rw [hc3 i, hb]
  intro q
  have hr : addp16 q q = packBits64 h ++ packBits64 h := by
    simp only [q, addp16_eq_addpB, ec0, ec1, ec2, ec3]
    exact movemask_core _ _
  rw [hr, lane64_append]
  rfl

end SimdJson.Proofs.NeonSteps
