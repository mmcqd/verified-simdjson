import Std.Tactic.BVDecide
import ProofLib.SepLogic.WP
import ProofLib.SepLogic.WP.StepsSimd
import ProofLib.SepLogic.SliceArray
import ProofLib.SepLogic.SymBlock.Tactic
import SimdJson.Spec.Stage1
import SimdJson.Proofs.Stage1Math
import SimdJson.Proofs.NeonSteps
import SimdJson.Generated.Stage1Code
import SimdJson.Generated.Stage1Labels
import SimdJson.Proofs.Stage1Prog
import ProofLib.GenDecodes

namespace SimdJson.Proofs.FlattenAsm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Generated
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.NeonSteps (splat32)

/-! ## Decoded instructions of the 4 Stage 1B flatten sites

The decode equations `stage1_decode_0xNNN` are generated from `stage1Words`; a fetch at
`base + 0xNNN#64` is `stage1_fetch base stage1_decode_0xNNN`. -/

/- BEGIN GENERATED DECODES -/
set_option maxRecDepth 100000 in
gen_decodes stage1Tree stage1 [0x2d8 → 0x3c8]
set_option maxRecDepth 100000 in
gen_decodes stage1Tree stage1 [0x420 → 0x548]
set_option maxRecDepth 100000 in
gen_decodes stage1Tree stage1 [0x974 → 0xb74]
set_option maxRecDepth 100000 in
gen_decodes stage1Tree stage1 [0xd8c → 0xe7c]
set_option maxRecDepth 100000 in
gen_decodes stage1Tree stage1 [0xef8 → 0x1020]
set_option maxRecDepth 100000 in
gen_decodes stage1Tree stage1 [0x1184 → 0x12b4]
/- END GENERATED DECODES -/

/-! ## Word arrays as byte lists: the LUT and output-buffer predicates -/

/-- Little-endian byte image of the `n` 32-bit words `f 0, …, f (n - 1)`. -/
def u32Bytes (n : Nat) (f : Nat → BitVec 32) : List (BitVec 8) :=
  (List.range (4 * n)).map (fun i => (f (i / 4)).extractLsb' (8 * (i % 4)) 8)

@[simp] theorem u32Bytes_length (n : Nat) (f : Nat → BitVec 32) : (u32Bytes n f).length = 4 * n := by
  simp [u32Bytes]

theorem u32Bytes_getElem? (n : Nat) (f : Nat → BitVec 32) (i : Nat) :
    (u32Bytes n f)[i]? = if i < 4 * n then some ((f (i / 4)).extractLsb' (8 * (i % 4)) 8) else none := by
  unfold u32Bytes
  by_cases h : i < 4 * n
  · simp [h]
  · simp [h]

theorem u32Bytes_getD (n : Nat) (f : Nat → BitVec 32) (i : Nat) (h : i < 4 * n) :
    (u32Bytes n f).getD i 0#8 = (f (i / 4)).extractLsb' (8 * (i % 4)) 8 := by
  rw [List.getD_eq_getElem?_getD, u32Bytes_getElem?]; simp [h]

/-- Read-only Stage 1 LUT: the 6144 words `stage1LutWord 0, …` (24576 bytes) at `lutBase`. -/
def stage1LutMem (lutBase : BitVec 64) : SepProp :=
  lutBase ↦ᵣ u32Bytes 6144 stage1LutWord

/-- Writable output buffer of `cap` 32-bit cells `arr 0, …, arr (cap - 1)` at `outBase`. -/
def u32Buf (outBase : BitVec 64) (cap : Nat) (arr : Nat → BitVec 32) : SepProp :=
  outBase ↦ₛ u32Bytes cap arr

/-- Four consecutive words `f i, …, f (i + 3)` as the lanes of a 128-bit vector (lane 0 lowest). -/
def lane4 (f : Nat → BitVec 32) (i : Nat) : BitVec 128 :=
  f (i + 3) ++ f (i + 2) ++ f (i + 1) ++ f i

/-- Lane `j` (32 bits) of a 128-bit vector. -/
def laneOf (q : BitVec 128) (j : Nat) : BitVec 32 := q.extractLsb' (32 * j) 32

/-- Overwrite `W` consecutive cells starting at `p` with `g 0, …, g (W - 1)`. -/
def writeN (arr : Nat → BitVec 32) (p W : Nat) (g : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun i => if p ≤ i ∧ i < p + W then g (i - p) else arr i

private theorem pack64_u32Bytes (n : Nat) (f : Nat → BitVec 32) (idx : Nat) (h : idx + 2 ≤ n) :
    pack64 ((u32Bytes n f).getD (4 * idx) 0#8) ((u32Bytes n f).getD (4 * idx + 1) 0#8)
      ((u32Bytes n f).getD (4 * idx + 2) 0#8) ((u32Bytes n f).getD (4 * idx + 3) 0#8)
      ((u32Bytes n f).getD (4 * idx + 4) 0#8) ((u32Bytes n f).getD (4 * idx + 5) 0#8)
      ((u32Bytes n f).getD (4 * idx + 6) 0#8) ((u32Bytes n f).getD (4 * idx + 7) 0#8) =
    f (idx + 1) ++ f idx := by
  rw [u32Bytes_getD _ _ _ (by omega), u32Bytes_getD _ _ _ (by omega), u32Bytes_getD _ _ _ (by omega),
    u32Bytes_getD _ _ _ (by omega), u32Bytes_getD _ _ _ (by omega), u32Bytes_getD _ _ _ (by omega),
    u32Bytes_getD _ _ _ (by omega), u32Bytes_getD _ _ _ (by omega)]
  have d0 : 4 * idx / 4 = idx := by omega
  have d1 : (4 * idx + 1) / 4 = idx := by omega
  have d2 : (4 * idx + 2) / 4 = idx := by omega
  have d3 : (4 * idx + 3) / 4 = idx := by omega
  have d4 : (4 * idx + 4) / 4 = idx + 1 := by omega
  have d5 : (4 * idx + 5) / 4 = idx + 1 := by omega
  have d6 : (4 * idx + 6) / 4 = idx + 1 := by omega
  have d7 : (4 * idx + 7) / 4 = idx + 1 := by omega
  have m0 : 4 * idx % 4 = 0 := by omega
  have m1 : (4 * idx + 1) % 4 = 1 := by omega
  have m2 : (4 * idx + 2) % 4 = 2 := by omega
  have m3 : (4 * idx + 3) % 4 = 3 := by omega
  have m4 : (4 * idx + 4) % 4 = 0 := by omega
  have m5 : (4 * idx + 5) % 4 = 1 := by omega
  have m6 : (4 * idx + 6) % 4 = 2 := by omega
  have m7 : (4 * idx + 7) % 4 = 3 := by omega
  rw [d0, d1, d2, d3, d4, d5, d6, d7, m0, m1, m2, m3, m4, m5, m6, m7]
  generalize f idx = a
  generalize f (idx + 1) = b
  unfold pack64
  bv_decide

/-- 64-bit load of two adjacent words from a read-only word array. -/
theorem SepLoad64.of_u32RO {a base : BitVec 64} {n : Nat} {f : Nat → BitVec 32} {F : SepProp}
    (idx : Nat) (h : idx + 2 ≤ n) (ha : base + BitVec.ofNat 64 (4 * idx) = a) :
    SepLoad64 a ((base ↦ᵣ u32Bytes n f) ∗ F) (f (idx + 1) ++ f idx) := by
  have := SepLoad64.of_pointsToBytesRO (P := (base ↦ᵣ u32Bytes n f) ∗ F) (F := F) (off := 4 * idx)
    rfl (by simp; omega) ha
  rwa [pack64_u32Bytes n f idx h] at this

/-- Overwrite cells `idx` and `idx + 1` with the two halves of `v`. -/
def set2 (f : Nat → BitVec 32) (idx : Nat) (v : BitVec 64) : Nat → BitVec 32 :=
  fun i => if i = idx then v.extractLsb' 0 32 else if i = idx + 1 then v.extractLsb' 32 32 else f i

private theorem write_getElem? (buf src : List (BitVec 8)) (off k : Nat)
    (h : off + src.length ≤ buf.length) :
    (ByteSlice.write buf off src)[k]? =
      if k < off then buf[k]? else if k < off + src.length then src[k - off]? else buf[k]? := by
  unfold ByteSlice.write
  have hlt : (buf.take off).length = off := by simp [List.length_take]; omega
  by_cases h1 : k < off
  · simp only [h1, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left (by omega)]
    simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k < off + src.length
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_left (by simp [hlt]; omega), List.getElem?_append_right (by omega), hlt]
    · simp only [h2, ↓reduceIte]
      rw [List.getElem?_append_right (by simp [hlt]; omega)]
      simp only [List.length_append, hlt, List.getElem?_drop]
      congr 1; omega

private theorem write64_u32Bytes (n : Nat) (f : Nat → BitVec 32) (idx : Nat) (v : BitVec 64)
    (h : idx + 2 ≤ n) :
    ByteSlice.write64 (u32Bytes n f) (4 * idx) v = u32Bytes n (set2 f idx v) := by
  apply List.ext_getElem?
  intro k
  have hlen : (ByteSlice.unpackLE 8 v).length = 8 := by simp [ByteSlice.unpackLE]
  rw [ByteSlice.write64, ByteSlice.writeLE, write_getElem? _ _ _ _ (by simp [hlen]; omega), hlen,
    u32Bytes_getElem?, u32Bytes_getElem?]
  by_cases h1 : k < 4 * idx
  · have hk : k < 4 * n := by omega
    have hd : k / 4 ≠ idx ∧ k / 4 ≠ idx + 1 := by omega
    simp [set2, h1, hk, hd.1, hd.2]
  · by_cases h2 : k < 4 * idx + 8
    · have hk : k < 4 * n := by omega
      obtain ⟨d, rfl⟩ : ∃ d, k = 4 * idx + d := ⟨k - 4 * idx, by omega⟩
      have hd8 : d < 8 := by omega
      simp only [h1, h2, hk, ↓reduceIte, Nat.add_sub_cancel_left, ByteSlice.unpackLE, set2]
      obtain ⟨t, r, rfl, ht, hr⟩ : ∃ t r, d = 4 * t + r ∧ t < 2 ∧ r < 4 :=
        ⟨d / 4, d % 4, by omega, by omega, by omega⟩
      have e1 : (4 * idx + (4 * t + r)) / 4 = idx + t := by omega
      have e2 : (4 * idx + (4 * t + r)) % 4 = r := by omega
      rw [e1, e2, List.getElem?_map, List.getElem?_range (by omega)]
      have ht' : t = 0 ∨ t = 1 := by omega
      have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases ht' with rfl | rfl <;> rcases hr' with rfl | rfl | rfl | rfl <;> simp <;> bv_decide
    · by_cases hk : k < 4 * n
      · have hd : k / 4 ≠ idx ∧ k / 4 ≠ idx + 1 := by omega
        simp [set2, h1, h2, hk, hd.1, hd.2]
      · simp [h1, h2, hk]

/-- 64-bit store of two adjacent words into a writable word array. -/
theorem SepStore64.of_u32 {a base : BitVec 64} {n : Nat} {f : Nat → BitVec 32} {L : SepProp}
    (idx : Nat) (v : BitVec 64) (h : idx + 2 ≤ n) (ha : base + BitVec.ofNat 64 (4 * idx) = a) :
    SepStore64 a v (L ∗ (base ↦ₛ u32Bytes n f)) (L ∗ (base ↦ₛ u32Bytes n (set2 f idx v))) := by
  have := SepStore64.of_pointsToBytes_here a base (u32Bytes n f) (4 * idx) v (by simp; omega) ha
  rw [write64_u32Bytes n f idx v h] at this
  exact this.right

theorem set2_set2_eq_writeN (f : Nat → BitVec 32) (idx : Nat) (q : BitVec 128) :
    set2 (set2 f idx (q.extractLsb' 0 64)) (idx + 2) (q.extractLsb' 64 64) =
      writeN f idx 4 (laneOf q) := by
  funext i
  simp only [set2, writeN, laneOf]
  by_cases hr : idx ≤ i ∧ i < idx + 4
  · obtain ⟨t, ht, rfl⟩ : ∃ t, t < 4 ∧ i = idx + t := ⟨i - idx, by omega, by omega⟩
    have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht' with rfl | rfl | rfl | rfl <;> simp [Nat.add_assoc] <;> bv_decide
  · have a0 : (i = idx) = False := by simp; omega
    have a1 : (i = idx + 1) = False := by simp; omega
    have a2 : (i = idx + 2) = False := by simp; omega
    have a3 : (i = idx + 2 + 1) = False := by simp; omega
    simp only [a0, a1, a2, a3, hr, ↓reduceIte]

/-! ## Lane-level semantics of the NEON operations used by Stage 1B -/

/-- Lane-wise 32-bit addition (`add.4s`). -/
def add4s (a b : BitVec 128) : BitVec 128 :=
  (laneOf a 3 + laneOf b 3) ++ (laneOf a 2 + laneOf b 2) ++
  (laneOf a 1 + laneOf b 1) ++ (laneOf a 0 + laneOf b 0)

theorem zipSimdLanes_add4s (a b : BitVec 128) :
    zipSimdLanes true 32 a b (fun x y => x + y) = add4s a b := by
  have hr : List.range' 0 4 = [0, 1, 2, 3] := rfl
  simp [zipSimdLanes, add4s, laneOf, hr]
  bv_decide

theorem exec_add4s (s : State) (rm rn rd : BitVec 5) :
    execInst (.simdThreeSame true false 2#2 rm 0x10#5 rn rd) s =
      (s.writeVReg128 rd (add4s (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  rw [← zipSimdLanes_add4s]
  rfl

/-- Population count of a byte as a byte (`cnt.8b` lane result). -/
def cnt8 (m : BitVec 8) : BitVec 8 := BitVec.ofNat 8 (bytePopcnt m)

/-- The eight per-byte population counts of `mask` packed little-endian (`cnt.8b` on `d`). -/
def popcntWord (mask : BitVec 64) : BitVec 64 :=
  packBytes8 (cnt8 (getByte8 mask 0)) (cnt8 (getByte8 mask 1)) (cnt8 (getByte8 mask 2))
    (cnt8 (getByte8 mask 3)) (cnt8 (getByte8 mask 4)) (cnt8 (getByte8 mask 5))
    (cnt8 (getByte8 mask 6)) (cnt8 (getByte8 mask 7))

private theorem lane_cnt (v : BitVec 128) (sh : Nat) (hsh : sh ≤ 56) :
    BitVec.ofNat 128 (List.countP (fun i => ((v >>> sh) &&& 255#128).getLsbD i) (List.range 8)) =
      (cnt8 (((v.truncate 64) >>> sh).truncate 8)).zeroExtend 128 := by
  have hc : List.countP (fun i => ((v >>> sh) &&& 255#128).getLsbD i) (List.range 8) =
      bytePopcnt (((v.truncate 64) >>> sh).truncate 8) := by
    unfold bytePopcnt bitsOfByte
    rw [List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro i hi
    rw [List.mem_range] at hi
    have h255 : (255#128).getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [h255, hi]
    intro _; omega
  rw [hc, cnt8]
  have hle := bytePopcnt_le_8 (((v.truncate 64) >>> sh).truncate 8)
  generalize bytePopcnt (((v.truncate 64) >>> sh).truncate 8) = n at hle ⊢
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem mapSimdLanes_cnt8b (v : BitVec 128) :
    mapSimdLanes false 8 v
        (fun a => BitVec.ofNat 128 ((List.range 8).countP (fun i => a.getLsbD i))) =
      (popcntWord (v.truncate 64)).zeroExtend 128 := by
  have hr : List.range' 0 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  simp only [mapSimdLanes, Bool.false_eq_true, ↓reduceIte, Nat.reduceDiv, BitVec.reduceHShiftLeft,
    BitVec.reduceSub, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.sub_zero, Nat.reduceAdd, Nat.add_one_sub_one, Nat.div_one, hr,
    List.forIn_pure_yield_eq_foldl, List.foldl_cons, Nat.zero_mul, Nat.one_mul, Nat.reduceMul,
    List.foldl_nil, bind_pure, Id.run_pure]
  rw [lane_cnt v 0 (by omega), lane_cnt v 8 (by omega), lane_cnt v 16 (by omega),
    lane_cnt v 24 (by omega), lane_cnt v 32 (by omega), lane_cnt v 40 (by omega),
    lane_cnt v 48 (by omega), lane_cnt v 56 (by omega)]
  have hp : ∀ x : BitVec 64, popcntWord x =
      packBytes8 (cnt8 ((x >>> 0).truncate 8)) (cnt8 ((x >>> 8).truncate 8))
        (cnt8 ((x >>> 16).truncate 8)) (cnt8 ((x >>> 24).truncate 8))
        (cnt8 ((x >>> 32).truncate 8)) (cnt8 ((x >>> 40).truncate 8))
        (cnt8 ((x >>> 48).truncate 8)) (cnt8 ((x >>> 56).truncate 8)) := fun _ => rfl
  rw [hp]
  generalize cnt8 ((v.truncate 64 >>> 0).truncate 8) = c0
  generalize cnt8 ((v.truncate 64 >>> 8).truncate 8) = c1
  generalize cnt8 ((v.truncate 64 >>> 16).truncate 8) = c2
  generalize cnt8 ((v.truncate 64 >>> 24).truncate 8) = c3
  generalize cnt8 ((v.truncate 64 >>> 32).truncate 8) = c4
  generalize cnt8 ((v.truncate 64 >>> 40).truncate 8) = c5
  generalize cnt8 ((v.truncate 64 >>> 48).truncate 8) = c6
  generalize cnt8 ((v.truncate 64 >>> 56).truncate 8) = c7
  unfold packBytes8
  bv_decide

theorem exec_cnt8b (s : State) (rn rd : BitVec 5) :
    execInst (.simdTwoRegMisc false false 0#2 5#5 rn rd) s =
      (s.writeVReg128 rd ((popcntWord ((s.readVReg128 rn).truncate 64)).zeroExtend 128)).advancePC := by
  rw [← mapSimdLanes_cnt8b]
  rfl

theorem exec_fmov_d_x (s : State) (rn rd : BitVec 5) :
    execInst (.fmovGprVec true 1#2 0#2 7#3 rn rd) s =
      (s.writeVReg128 rd ((s.readReg64 (Reg.fromZRBits rn)).zeroExtend 128)).advancePC := rfl

theorem exec_fmov_x_d (s : State) (rn rd : BitVec 5) :
    execInst (.fmovGprVec true 1#2 0#2 6#3 rn rd) s =
      (s.writeReg64 (Reg.fromZRBits rd) ((s.readVReg128 rn).truncate 64)).advancePC := rfl

theorem exec_mov16b (s : State) (rn rd : BitVec 5) :
    execInst (.simdThreeSame true false 2#2 rn 3#5 rn rd) s =
      (s.writeVReg128 rd (s.readVReg128 rn)).advancePC := by
  have h : s.readVReg128 rn ||| s.readVReg128 rn = s.readVReg128 rn := BitVec.or_self
  conv => rhs; rw [← h]
  rfl

theorem exec_movi4s_8 (s : State) (rd : BitVec 5) :
    execInst (.simdImmShift true false 0#4 0#3 0#5 8#5 rd) s =
      (s.writeVReg128 rd (splat32 8#32)).advancePC :=
  NeonSteps.exec_movi4s id 0#3 8#5 rd s

/-! ## `SepWP` step rules for the NEON register operations -/

/-- Closes `base + k#64 + 4#64 = base + k'#64` for literal offsets. -/
macro "pc4" : tactic => `(tactic| (rw [BitVec.add_assoc]; rfl))

section Steps

variable {prog : Program} {tgt : BitVec 64} {s : State} {P : SepProp}
  {post : State → SepProp → Prop} {pc pc' : BitVec 64}

private theorem evalInst_simdThreeSame (q u : Bool) (size : BitVec 2) (rm opcode rn rd : BitVec 5)
    (t : State) :
    prog.evalInst (.simdThreeSame q u size rm opcode rn rd) t =
      execInst (.simdThreeSame q u size rm opcode rn rd) t := rfl

private theorem evalInst_simdTwoRegMisc (q u : Bool) (size : BitVec 2) (opcode rn rd : BitVec 5)
    (t : State) :
    prog.evalInst (.simdTwoRegMisc q u size opcode rn rd) t =
      execInst (.simdTwoRegMisc q u size opcode rn rd) t := rfl

private theorem evalInst_fmovGprVec (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (rn rd : BitVec 5) (t : State) :
    prog.evalInst (.fmovGprVec sf ftype rmode opcode rn rd) t =
      execInst (.fmovGprVec sf ftype rmode opcode rn rd) t := rfl

private theorem evalInst_simdImmShift (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc rn rd : BitVec 5) (t : State) :
    prog.evalInst (.simdImmShift q op immh immb opc rn rd) t =
      execInst (.simdImmShift q op immh immb opc rn rd) t := rfl

/-- `add.4s vd, vn, vm`. -/
theorem step_add4s {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 2#2 rm 0x10#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (add4s a b)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hpc'
  refine SepWP.step_pure hpc hrun hfetch
    (s' := (s.writeVReg128 rd (add4s a b)).setPC (pc + 4#64)) ?_ ?_ hnext
  · subst hn hm
    rw [evalInst_simdThreeSame]
    rw [exec_add4s]; cases s; rfl
  · cases s; rfl

/-- `cnt.8b vd, vn`. -/
theorem step_cnt8b {rn rd : BitVec 5} {v : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdTwoRegMisc false false 0#2 5#5 rn rd))
    (hn : s.readVReg128 rn = v)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt
      ((s.writeVReg128 rd ((popcntWord (v.truncate 64)).zeroExtend 128)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hpc'
  refine SepWP.step_pure hpc hrun hfetch
    (s' := (s.writeVReg128 rd ((popcntWord (v.truncate 64)).zeroExtend 128)).setPC (pc + 4#64))
    ?_ ?_ hnext
  · subst hn
    rw [evalInst_simdTwoRegMisc, exec_cnt8b]; cases s; rfl
  · cases s; rfl

/-- `fmov dd, xn`. -/
theorem step_fmov_d_x {rn rd : BitVec 5} {r : Reg} {x : BitVec 64}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec true 1#2 0#2 7#3 rn rd))
    (hr : Reg.fromZRBits rn = r) (hx : s.readReg64 r = x)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (x.zeroExtend 128)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hpc'
  refine SepWP.step_pure hpc hrun hfetch
    (s' := (s.writeVReg128 rd (x.zeroExtend 128)).setPC (pc + 4#64)) ?_ ?_ hnext
  · subst hr hx
    rw [evalInst_fmovGprVec, exec_fmov_d_x]; cases s; rfl
  · cases s; rfl

/-- `fmov xd, dn`. -/
theorem step_fmov_x_d {rn rd : BitVec 5} {r : Reg} {v : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec true 1#2 0#2 6#3 rn rd))
    (hr : Reg.fromZRBits rd = r) (hv : s.readVReg128 rn = v)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeReg64 r (v.truncate 64)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hpc'
  refine SepWP.step_pure hpc hrun hfetch
    (s' := (s.writeReg64 r (v.truncate 64)).setPC (pc + 4#64)) ?_ ?_ hnext
  · subst hr hv
    rw [evalInst_fmovGprVec, exec_fmov_x_d]; cases s; rfl
  · cases s; rfl

/-- `mov.16b vd, vn` (`orr.16b vd, vn, vn`). -/
theorem step_mov16b {rn rd : BitVec 5} {v : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true false 2#2 rn 3#5 rn rd))
    (hv : s.readVReg128 rn = v)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd v).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hpc'
  refine SepWP.step_pure hpc hrun hfetch
    (s' := (s.writeVReg128 rd v).setPC (pc + 4#64)) ?_ ?_ hnext
  · subst hv
    rw [evalInst_simdThreeSame, exec_mov16b]; cases s; rfl
  · cases s; rfl

/-- `movi.4s vd, #8`. -/
theorem step_movi4s_8 {rd : BitVec 5}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdImmShift true false 0#4 0#3 0#5 8#5 rd))
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (splat32 8#32)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hpc'
  refine SepWP.step_pure hpc hrun hfetch
    (s' := (s.writeVReg128 rd (splat32 8#32)).setPC (pc + 4#64)) ?_ ?_ hnext
  · rw [evalInst_simdImmShift, exec_movi4s_8]; cases s; rfl
  · cases s; rfl

/-- `dup.4s vd, wn` producing `splat32 v`. -/
theorem step_dup4s_val {rn rd : BitVec 5} {r : Reg} {v : BitVec 32}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup true false 0b00100#5 0b0001#4 rn rd))
    (hr : Reg.fromZRBits rn = r) (hv : (s.readReg64 r).truncate 32 = v)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (splat32 v)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hr hv hpc'
  exact NeonSteps.step_dup4s hpc hrun hfetch rfl hnext

/-! ## `SepWP` step rules for the LUT loads and output-buffer stores -/

private theorem lane4_split (f : Nat → BitVec 32) (i : Nat) :
    (f (i + 2 + 1) ++ f (i + 2)) ++ (f (i + 1) ++ f i) = lane4 f i := by
  unfold lane4
  have : i + 2 + 1 = i + 3 := by omega
  rw [this]
  generalize f (i + 3) = a
  generalize f (i + 2) = b
  generalize f (i + 1) = c
  generalize f i = d
  bv_decide

/-- Fast-path lookup `ldr q, [xb, xi, lsl #4]` with `xb = lutBase + 4096 * c` (`c < 4`) and
    `xi = m < 256`: loads the four words `stage1LutWord (c * 1024 + m * 4 + j)`, `j < 4`. -/
theorem step_lut_ldr {F : SepProp} {vt rb ri : BitVec 5} {lutBase m : BitVec 64} {n idx : Nat} (c : Nat)
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc =
      some (.ldrSimd .Q128 vt (.RegOffset (.gpr rb) (.gpr ri) .UXTX 4)))
    (hrb : s.readReg64 (.gpr rb) = lutBase + BitVec.ofNat 64 (4096 * c))
    (hri : s.readReg64 (.gpr ri) = m) (hc : c < 4) (hn : m.toNat = n) (hm : n < 256)
    (hidx : idx = c * 1024 + n * 4)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt
      ((s.writeVReg128 vt (lane4 stage1LutWord idx)).setPC pc')
      (stage1LutMem lutBase ∗ F) post) :
    SepWP prog tgt s (stage1LutMem lutBase ∗ F) post := by
  subst hpc' hn hidx
  have haddr : evalAddrMode s (.RegOffset (.gpr rb) (.gpr ri) .UXTX 4) =
      (lutBase + BitVec.ofNat 64 (4096 * c) + m <<< 4, none) := by
    show (s.readReg64 (.gpr rb) + (s.readReg64 (.gpr ri)) <<< 4, none) = _
    rw [hrb, hri]
  have hsh : (m <<< 4).toNat = m.toNat * 16 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine SepWP.step_ldrSimd128 hpc hrun hfetch rfl haddr rfl
    (SepLoad64.of_u32RO (c * 1024 + m.toNat * 4) (by omega) ?_)
    (SepLoad64.of_u32RO (c * 1024 + m.toNat * 4 + 2) (by omega) ?_) ?_ hnext
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsh]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsh]; omega
  · rw [lane4_split]; rfl

/-- Dense-path lookup `ldp q1, q2, [xb]` with `xb = lutBase + 16384 + (m <<< 5)`, `m < 256`:
    loads the eight words `stage1LutWord (4096 + m * 8 + j)`, `j < 8`. -/
theorem step_lut_ldp {F : SepProp} {vt1 vt2 rb : BitVec 5} {lutBase m : BitVec 64} {n : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.ldpSimd .Q128 vt1 vt2 (.Offset (.gpr rb) 0#64)))
    (hrb : s.readReg64 (.gpr rb) = lutBase + 16384#64 + m <<< 5) (hn : m.toNat = n) (hm : n < 256)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt
      (((s.writeVReg128 vt1 (lane4 stage1LutWord (4096 + n * 8))).writeVReg128 vt2
        (lane4 stage1LutWord (4096 + n * 8 + 4))).setPC pc')
      (stage1LutMem lutBase ∗ F) post) :
    SepWP prog tgt s (stage1LutMem lutBase ∗ F) post := by
  subst hpc' hn
  have haddr : evalAddrMode s (.Offset (.gpr rb) 0#64) =
      (lutBase + 16384#64 + m <<< 5 + 0#64, none) := by
    show (s.readReg64 (.gpr rb) + 0#64, none) = _
    rw [hrb]
  have hsh : (m <<< 5).toNat = m.toNat * 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine SepWP.step_ldpSimd128 hpc hrun hfetch rfl haddr rfl rfl rfl
    (SepLoad64.of_u32RO (4096 + m.toNat * 8) (by omega) ?_)
    (SepLoad64.of_u32RO (4096 + m.toNat * 8 + 2) (by omega) ?_)
    (SepLoad64.of_u32RO (4096 + m.toNat * 8 + 4) (by omega) ?_)
    (SepLoad64.of_u32RO (4096 + m.toNat * 8 + 4 + 2) (by omega) ?_) ?_ hnext
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsh]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsh]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsh]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hsh]; omega
  · rw [lane4_split, lane4_split]; rfl

/-- `str q, [xb]` into the output buffer at word index `idx` (`idx + 4 ≤ cap`). -/
theorem step_out_str {L : SepProp} {vt rb : BitVec 5} {outBase : BitVec 64} {cap : Nat}
    {arr : Nat → BitVec 32} {q : BitVec 128} (idx : Nat)
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.strSimd .Q128 vt (.Offset (.gpr rb) 0#64)))
    (hrb : s.readReg64 (.gpr rb) = outBase + BitVec.ofNat 64 (4 * idx))
    (hv : s.readVReg128 vt = q) (hidx : idx + 4 ≤ cap)
    (hpc' : pc + 4#64 = pc')
    (hnext : ∀ m' : Memory, SepWP prog tgt ((s.setPC pc').setMem m')
      (L ∗ u32Buf outBase cap (writeN arr idx 4 (laneOf q))) post) :
    SepWP prog tgt s (L ∗ u32Buf outBase cap arr) post := by
  subst hpc'
  have haddr : evalAddrMode s (.Offset (.gpr rb) 0#64) =
      (outBase + BitVec.ofNat 64 (4 * idx) + 0#64, none) := by
    show (s.readReg64 (.gpr rb) + 0#64, none) = _
    rw [hrb]
  rw [← set2_set2_eq_writeN] at hnext
  subst hv
  refine SepWP.step_strSimd128 hpc hrun hfetch rfl haddr rfl rfl rfl
    (SepStore64.of_u32 idx _ (by omega) ?_)
    (SepStore64.of_u32 (idx + 2) _ (by omega) ?_) rfl hnext
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- `stp q1, q2, [xb]` into the output buffer at word index `idx` (`idx + 8 ≤ cap`). -/
theorem step_out_stp {L : SepProp} {vt1 vt2 rb : BitVec 5} {outBase : BitVec 64} {cap : Nat}
    {arr : Nat → BitVec 32} {q1 q2 : BitVec 128} (idx : Nat)
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.stpSimd .Q128 vt1 vt2 (.Offset (.gpr rb) 0#64)))
    (hrb : s.readReg64 (.gpr rb) = outBase + BitVec.ofNat 64 (4 * idx))
    (hv1 : s.readVReg128 vt1 = q1) (hv2 : s.readVReg128 vt2 = q2) (hidx : idx + 8 ≤ cap)
    (hpc' : pc + 4#64 = pc')
    (hnext : ∀ m' : Memory, SepWP prog tgt ((s.setPC pc').setMem m')
      (L ∗ u32Buf outBase cap (writeN (writeN arr idx 4 (laneOf q1)) (idx + 4) 4 (laneOf q2))) post) :
    SepWP prog tgt s (L ∗ u32Buf outBase cap arr) post := by
  subst hpc'
  have haddr : evalAddrMode s (.Offset (.gpr rb) 0#64) =
      (outBase + BitVec.ofNat 64 (4 * idx) + 0#64, none) := by
    show (s.readReg64 (.gpr rb) + 0#64, none) = _
    rw [hrb]
  rw [← set2_set2_eq_writeN, ← set2_set2_eq_writeN] at hnext
  subst hv1 hv2
  refine SepWP.step_stpSimd128 hpc hrun hfetch rfl haddr rfl rfl rfl rfl rfl rfl rfl
    (SepStore64.of_u32 idx _ (by omega) ?_)
    (SepStore64.of_u32 (idx + 2) _ (by omega) ?_)
    (SepStore64.of_u32 (idx + 4) _ (by omega) ?_)
    (SepStore64.of_u32 (idx + 4 + 2) _ (by omega) ?_) rfl hnext
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

end Steps

/-! ## Pure model of the flatten writes -/

/-- Byte `k` of `mask` (`= getByte8 mask k` for `k < 8`). -/
def byteAt (mask : BitVec 64) (k : Nat) : BitVec 8 := (mask >>> (k * 8)).truncate 8

/-- Population count of byte `k` of `mask`. -/
def cntAt (mask : BitVec 64) (k : Nat) : Nat := bytePopcnt (byteAt mask k)

/-- Number of set bits in bytes `0, …, k - 1` of `mask`. -/
def preCnt (mask : BitVec 64) : Nat → Nat
  | 0 => 0
  | k + 1 => preCnt mask k + cntAt mask k

/-- Output words contributed by byte `k` of `mask`. -/
def segAt (mask : BitVec 64) (baseIdx : BitVec 32) (k : Nat) : List (BitVec 32) :=
  (bitsOfByte (byteAt mask k)).map (fun b => baseIdx + BitVec.ofNat 32 (b + k * 8))

/-- Output words contributed by bytes `0, …, k - 1` of `mask`. -/
def segsUpTo (mask : BitVec 64) (baseIdx : BitVec 32) : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => segsUpTo mask baseIdx k ++ segAt mask baseIdx k

theorem segAt_length (mask : BitVec 64) (baseIdx : BitVec 32) (k : Nat) :
    (segAt mask baseIdx k).length = cntAt mask k := by
  simp [segAt, cntAt, bytePopcnt]

theorem segsUpTo_length (mask : BitVec 64) (baseIdx : BitVec 32) (k : Nat) :
    (segsUpTo mask baseIdx k).length = preCnt mask k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [segsUpTo, preCnt, ih, segAt_length]

theorem segsUpTo_eight (mask : BitVec 64) (baseIdx : BitVec 32) :
    segsUpTo mask baseIdx 8 = (bitsOfU64 mask).map (fun b => baseIdx + BitVec.ofNat 32 b) := by
  rw [bitsOfU64_eq_flatMap_bytes]
  have hfin : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hfin]
  have v3 : ((3 : Fin 8) : Nat) = 3 := rfl
  have v4 : ((4 : Fin 8) : Nat) = 4 := rfl
  have v5 : ((5 : Fin 8) : Nat) = 5 := rfl
  have v6 : ((6 : Fin 8) : Nat) = 6 := rfl
  have v7 : ((7 : Fin 8) : Nat) = 7 := rfl
  simp [segsUpTo, segAt, byteAt, getByte8, List.map_append, List.map_map, Function.comp_def,
    v3, v4, v5, v6, v7]

theorem bitsOfU64_length (mask : BitVec 64) : (bitsOfU64 mask).length = preCnt mask 8 := by
  have h := congrArg List.length (segsUpTo_eight mask 0#32)
  rw [segsUpTo_length, List.length_map] at h
  exact h.symm

theorem cntAt_le_8 (mask : BitVec 64) (k : Nat) : cntAt mask k ≤ 8 := bytePopcnt_le_8 _

/-- Invariant of the flatten writes: cells below `written` are untouched and the cells from
    `written` on hold the list `L`. -/
def FlatInv (arr0 arr : Nat → BitVec 32) (written : Nat) (L : List (BitVec 32)) : Prop :=
  (∀ i, i < written → arr i = arr0 i) ∧ (∀ j, j < L.length → L[j]? = some (arr (written + j)))

theorem FlatInv.init (arr : Nat → BitVec 32) (written : Nat) : FlatInv arr arr written [] :=
  ⟨fun _ _ => rfl, fun _ hj => absurd hj (by simp)⟩

theorem FlatInv.step {arr0 arr : Nat → BitVec 32} {written : Nat} {mask : BitVec 64}
    {baseIdx : BitVec 32} {k : Nat} (h : FlatInv arr0 arr written (segsUpTo mask baseIdx k))
    (W : Nat) (g : Nat → BitVec 32) (hW : cntAt mask k ≤ W)
    (hg : ∀ j, j < cntAt mask k → (segAt mask baseIdx k)[j]? = some (g j)) :
    FlatInv arr0 (writeN arr (written + preCnt mask k) W g) written
      (segsUpTo mask baseIdx (k + 1)) := by
  obtain ⟨hlow, hmid⟩ := h
  have hlen := segsUpTo_length mask baseIdx k
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have hn : ¬ (written + preCnt mask k ≤ i ∧ i < written + preCnt mask k + W) := by omega
    simp only [writeN, hn, ↓reduceIte]
    exact hlow i hi
  · simp only [segsUpTo, List.length_append, hlen, segAt_length] at hj
    simp only [segsUpTo]
    by_cases hj1 : j < preCnt mask k
    · rw [List.getElem?_append_left (by omega), hmid j (by omega)]
      have hn : ¬ (written + preCnt mask k ≤ written + j ∧
          written + j < written + preCnt mask k + W) := by omega
      simp only [writeN, hn, ↓reduceIte]
    · rw [List.getElem?_append_right (by omega), hlen, hg (j - preCnt mask k) (by omega)]
      have hc : written + preCnt mask k ≤ written + j ∧
          written + j < written + preCnt mask k + W := by omega
      have he : written + j - (written + preCnt mask k) = j - preCnt mask k := by omega
      simp only [writeN, hc, and_self, ↓reduceIte, he]

theorem writeN_4_4 (arr : Nat → BitVec 32) (p : Nat) (g1 g2 : Nat → BitVec 32) :
    writeN (writeN arr p 4 g1) (p + 4) 4 g2 =
      writeN arr p 8 (fun j => if j < 4 then g1 j else g2 (j - 4)) := by
  funext i
  simp only [writeN]
  repeat' split
  all_goals first | rfl | (congr 1; omega) | (exfalso; omega)

/-! ## Lane arithmetic -/

theorem laneOf_add4s (a b : BitVec 128) (j : Nat) (hj : j < 4) :
    laneOf (add4s a b) j = laneOf a j + laneOf b j := by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl <;> (simp only [laneOf, add4s]; bv_decide)

theorem laneOf_lane4 (f : Nat → BitVec 32) (i j : Nat) (hj : j < 4) :
    laneOf (lane4 f i) j = f (i + j) := by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl
  · show laneOf (lane4 f i) 0 = f i
    unfold laneOf lane4
    generalize f (i + 3) = a
    generalize f (i + 2) = b
    generalize f (i + 1) = c
    generalize f i = d
    bv_decide
  · show laneOf (lane4 f i) 1 = f (i + 1)
    unfold laneOf lane4
    generalize f (i + 3) = a
    generalize f (i + 2) = b
    generalize f (i + 1) = c
    generalize f i = d
    bv_decide
  · show laneOf (lane4 f i) 2 = f (i + 2)
    unfold laneOf lane4
    generalize f (i + 3) = a
    generalize f (i + 2) = b
    generalize f (i + 1) = c
    generalize f i = d
    bv_decide
  · show laneOf (lane4 f i) 3 = f (i + 3)
    unfold laneOf lane4
    generalize f (i + 3) = a
    generalize f (i + 2) = b
    generalize f (i + 1) = c
    generalize f i = d
    bv_decide

theorem laneOf_splat32 (x : BitVec 32) (j : Nat) (hj : j < 4) : laneOf (splat32 x) j = x := by
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj' with rfl | rfl | rfl | rfl <;> (simp only [laneOf, splat32]; bv_decide)

theorem add4s_splat32 (a b : BitVec 32) : add4s (splat32 a) (splat32 b) = splat32 (a + b) := by
  simp only [add4s, splat32, laneOf]
  bv_decide

theorem ofNat32_add8 (n : Nat) : BitVec.ofNat 32 n + 8#32 = BitVec.ofNat 32 (n + 8) := by
  rw [BitVec.ofNat_add]

/-! ## Byte fields of 64-bit words -/

private theorem word_fields (p : BitVec 64) :
    p &&& 255#64 = (getByte8 p 0).zeroExtend 64 ∧
    p >>> 8 &&& 255#64 = (getByte8 p 1).zeroExtend 64 ∧
    p >>> 16 &&& 255#64 = (getByte8 p 2).zeroExtend 64 ∧
    p >>> 24 &&& 255#64 = (getByte8 p 3).zeroExtend 64 ∧
    p >>> 32 &&& 255#64 = (getByte8 p 4).zeroExtend 64 ∧
    p >>> 40 &&& 255#64 = (getByte8 p 5).zeroExtend 64 ∧
    p >>> 48 &&& 255#64 = (getByte8 p 6).zeroExtend 64 ∧
    p >>> 56 = (getByte8 p 7).zeroExtend 64 := by
  have f0 : p &&& 255#64 = (getByte8 p 0).zeroExtend 64 := by
    show _ = ((p >>> 0).truncate 8).zeroExtend 64
    bv_decide
  have f1 : p >>> 8 &&& 255#64 = (getByte8 p 1).zeroExtend 64 := by
    show _ = ((p >>> 8).truncate 8).zeroExtend 64
    bv_decide
  have f2 : p >>> 16 &&& 255#64 = (getByte8 p 2).zeroExtend 64 := by
    show _ = ((p >>> 16).truncate 8).zeroExtend 64
    bv_decide
  have f3 : p >>> 24 &&& 255#64 = (getByte8 p 3).zeroExtend 64 := by
    show _ = ((p >>> 24).truncate 8).zeroExtend 64
    bv_decide
  have f4 : p >>> 32 &&& 255#64 = (getByte8 p 4).zeroExtend 64 := by
    show _ = ((p >>> 32).truncate 8).zeroExtend 64
    bv_decide
  have f5 : p >>> 40 &&& 255#64 = (getByte8 p 5).zeroExtend 64 := by
    show _ = ((p >>> 40).truncate 8).zeroExtend 64
    bv_decide
  have f6 : p >>> 48 &&& 255#64 = (getByte8 p 6).zeroExtend 64 := by
    show _ = ((p >>> 48).truncate 8).zeroExtend 64
    bv_decide
  have f7 : p >>> 56 = (getByte8 p 7).zeroExtend 64 := by
    show _ = ((p >>> 56).truncate 8).zeroExtend 64
    bv_decide
  exact ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩

private theorem zext8_toNat (x : BitVec 8) : (x.zeroExtend 64).toNat = x.toNat := by
  simp [BitVec.toNat_setWidth]; omega

private theorem zext8_ofNat (x : BitVec 8) (n : Nat) (h : x.toNat = n) :
    x.zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [zext8_toNat, h, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem cnt8_toNat (m : BitVec 8) : (cnt8 m).toNat = bytePopcnt m := by
  have := bytePopcnt_le_8 m
  simp [cnt8]; omega

theorem mask_fields (mask : BitVec 64) :
    (mask &&& 255#64).toNat = (byteAt mask 0).toNat ∧
    (mask >>> 8 &&& 255#64).toNat = (byteAt mask 1).toNat ∧
    (mask >>> 16 &&& 255#64).toNat = (byteAt mask 2).toNat ∧
    (mask >>> 24 &&& 255#64).toNat = (byteAt mask 3).toNat ∧
    (mask >>> 32 &&& 255#64).toNat = (byteAt mask 4).toNat ∧
    (mask >>> 40 &&& 255#64).toNat = (byteAt mask 5).toNat ∧
    (mask >>> 48 &&& 255#64).toNat = (byteAt mask 6).toNat ∧
    (mask >>> 56).toNat = (byteAt mask 7).toNat := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := word_fields mask
  exact ⟨by rw [f0]; exact zext8_toNat _, by rw [f1]; exact zext8_toNat _,
    by rw [f2]; exact zext8_toNat _, by rw [f3]; exact zext8_toNat _,
    by rw [f4]; exact zext8_toNat _, by rw [f5]; exact zext8_toNat _,
    by rw [f6]; exact zext8_toNat _, by rw [f7]; exact zext8_toNat _⟩

private theorem packBytes8_fields (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    getByte8 (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) 0 = c0 ∧
    getByte8 (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) 1 = c1 ∧
    getByte8 (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) 2 = c2 ∧
    getByte8 (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) 3 = c3 ∧
    getByte8 (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) 4 = c4 ∧
    getByte8 (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) 5 = c5 ∧
    getByte8 (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) 6 = c6 ∧
    getByte8 (packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) 7 = c7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ((packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) >>> 0).truncate 8 = c0
    unfold packBytes8; bv_decide
  · show ((packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) >>> 8).truncate 8 = c1
    unfold packBytes8; bv_decide
  · show ((packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) >>> 16).truncate 8 = c2
    unfold packBytes8; bv_decide
  · show ((packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) >>> 24).truncate 8 = c3
    unfold packBytes8; bv_decide
  · show ((packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) >>> 32).truncate 8 = c4
    unfold packBytes8; bv_decide
  · show ((packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) >>> 40).truncate 8 = c5
    unfold packBytes8; bv_decide
  · show ((packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) >>> 48).truncate 8 = c6
    unfold packBytes8; bv_decide
  · show ((packBytes8 c0 c1 c2 c3 c4 c5 c6 c7) >>> 56).truncate 8 = c7
    unfold packBytes8; bv_decide

/-- The byte fields of `popcntWord mask` are the per-byte population counts. -/
theorem popcnt_fields (mask : BitVec 64) :
    popcntWord mask &&& 255#64 = BitVec.ofNat 64 (cntAt mask 0) ∧
    popcntWord mask >>> 8 &&& 255#64 = BitVec.ofNat 64 (cntAt mask 1) ∧
    popcntWord mask >>> 16 &&& 255#64 = BitVec.ofNat 64 (cntAt mask 2) ∧
    popcntWord mask >>> 24 &&& 255#64 = BitVec.ofNat 64 (cntAt mask 3) ∧
    popcntWord mask >>> 32 &&& 255#64 = BitVec.ofNat 64 (cntAt mask 4) ∧
    popcntWord mask >>> 40 &&& 255#64 = BitVec.ofNat 64 (cntAt mask 5) ∧
    popcntWord mask >>> 48 &&& 255#64 = BitVec.ofNat 64 (cntAt mask 6) ∧
    popcntWord mask >>> 56 = BitVec.ofNat 64 (cntAt mask 7) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := word_fields (popcntWord mask)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := packBytes8_fields (cnt8 (getByte8 mask 0))
    (cnt8 (getByte8 mask 1)) (cnt8 (getByte8 mask 2)) (cnt8 (getByte8 mask 3))
    (cnt8 (getByte8 mask 4)) (cnt8 (getByte8 mask 5)) (cnt8 (getByte8 mask 6))
    (cnt8 (getByte8 mask 7))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f0]; exact zext8_ofNat _ _ (by rw [popcntWord, g0]; exact cnt8_toNat _)
  · rw [f1]; exact zext8_ofNat _ _ (by rw [popcntWord, g1]; exact cnt8_toNat _)
  · rw [f2]; exact zext8_ofNat _ _ (by rw [popcntWord, g2]; exact cnt8_toNat _)
  · rw [f3]; exact zext8_ofNat _ _ (by rw [popcntWord, g3]; exact cnt8_toNat _)
  · rw [f4]; exact zext8_ofNat _ _ (by rw [popcntWord, g4]; exact cnt8_toNat _)
  · rw [f5]; exact zext8_ofNat _ _ (by rw [popcntWord, g5]; exact cnt8_toNat _)
  · rw [f6]; exact zext8_ofNat _ _ (by rw [popcntWord, g6]; exact cnt8_toNat _)
  · rw [f7]; exact zext8_ofNat _ _ (by rw [popcntWord, g7]; exact cnt8_toNat _)

private theorem cnt8_le4 (m : BitVec 8) (h : bytePopcnt m ≤ 4) : cnt8 m ≤ 4#8 := by
  rw [BitVec.le_def, cnt8_toNat]; exact h

private theorem preCnt_le4 (mask : BitVec 64) (hle : ∀ k, k < 8 → cntAt mask k ≤ 4) (k : Nat)
    (hk : k ≤ 8) : preCnt mask k ≤ 4 * k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := ih (by omega)
    have := hle k (by omega)
    show preCnt mask k + cntAt mask k ≤ 4 * (k + 1)
    omega

private theorem add_cnt8_toNat (x m : BitVec 8) (n c : Nat) (hx : x.toNat = n)
    (hc : bytePopcnt m = c) (hb : n + c < 256) : (x + cnt8 m).toNat = n + c := by
  rw [BitVec.toNat_add, hx, cnt8_toNat, hc]; omega

/-- When every byte of `mask` has at most 4 set bits, the byte fields of
    `popcntWord mask * 0x0101010101010101` are the running prefix sums of the counts. -/
theorem prefix_fields (mask : BitVec 64) (hle : ∀ k, k < 8 → cntAt mask k ≤ 4) :
    (popcntWord mask * 72340172838076673#64) &&& 255#64 = BitVec.ofNat 64 (preCnt mask 1) ∧
    (popcntWord mask * 72340172838076673#64) >>> 8 &&& 255#64 = BitVec.ofNat 64 (preCnt mask 2) ∧
    (popcntWord mask * 72340172838076673#64) >>> 16 &&& 255#64 = BitVec.ofNat 64 (preCnt mask 3) ∧
    (popcntWord mask * 72340172838076673#64) >>> 24 &&& 255#64 = BitVec.ofNat 64 (preCnt mask 4) ∧
    (popcntWord mask * 72340172838076673#64) >>> 32 &&& 255#64 = BitVec.ofNat 64 (preCnt mask 5) ∧
    (popcntWord mask * 72340172838076673#64) >>> 40 &&& 255#64 = BitVec.ofNat 64 (preCnt mask 6) ∧
    (popcntWord mask * 72340172838076673#64) >>> 48 &&& 255#64 = BitVec.ofNat 64 (preCnt mask 7) ∧
    (popcntWord mask * 72340172838076673#64) >>> 56 = BitVec.ofNat 64 (preCnt mask 8) := by
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ :=
    word_fields (popcntWord mask * 72340172838076673#64)
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7⟩ := swar_mul_prefix_sum (cnt8 (getByte8 mask 0))
    (cnt8 (getByte8 mask 1)) (cnt8 (getByte8 mask 2)) (cnt8 (getByte8 mask 3))
    (cnt8 (getByte8 mask 4)) (cnt8 (getByte8 mask 5)) (cnt8 (getByte8 mask 6))
    (cnt8 (getByte8 mask 7)) (cnt8_le4 _ (hle 0 (by omega))) (cnt8_le4 _ (hle 1 (by omega)))
    (cnt8_le4 _ (hle 2 (by omega))) (cnt8_le4 _ (hle 3 (by omega)))
    (cnt8_le4 _ (hle 4 (by omega))) (cnt8_le4 _ (hle 5 (by omega)))
    (cnt8_le4 _ (hle 6 (by omega))) (cnt8_le4 _ (hle 7 (by omega)))
  have t0 : (cnt8 (getByte8 mask 0)).toNat = preCnt mask 1 := by
    rw [cnt8_toNat]
    show cntAt mask 0 = 0 + cntAt mask 0
    omega
  have t1 : (cnt8 (getByte8 mask 0) + cnt8 (getByte8 mask 1)).toNat = preCnt mask 2 :=
    add_cnt8_toNat _ _ (preCnt mask 1) (cntAt mask 1) t0 rfl
      (by have := preCnt_le4 mask hle 1 (by omega); have := hle 1 (by omega); omega)
  have t2 : (cnt8 (getByte8 mask 0) + cnt8 (getByte8 mask 1) + cnt8 (getByte8 mask 2)).toNat = preCnt mask 3 :=
    add_cnt8_toNat _ _ (preCnt mask 2) (cntAt mask 2) t1 rfl
      (by have := preCnt_le4 mask hle 2 (by omega); have := hle 2 (by omega); omega)
  have t3 : (cnt8 (getByte8 mask 0) + cnt8 (getByte8 mask 1) + cnt8 (getByte8 mask 2) + cnt8 (getByte8 mask 3)).toNat = preCnt mask 4 :=
    add_cnt8_toNat _ _ (preCnt mask 3) (cntAt mask 3) t2 rfl
      (by have := preCnt_le4 mask hle 3 (by omega); have := hle 3 (by omega); omega)
  have t4 : (cnt8 (getByte8 mask 0) + cnt8 (getByte8 mask 1) + cnt8 (getByte8 mask 2) + cnt8 (getByte8 mask 3) + cnt8 (getByte8 mask 4)).toNat = preCnt mask 5 :=
    add_cnt8_toNat _ _ (preCnt mask 4) (cntAt mask 4) t3 rfl
      (by have := preCnt_le4 mask hle 4 (by omega); have := hle 4 (by omega); omega)
  have t5 : (cnt8 (getByte8 mask 0) + cnt8 (getByte8 mask 1) + cnt8 (getByte8 mask 2) + cnt8 (getByte8 mask 3) + cnt8 (getByte8 mask 4) + cnt8 (getByte8 mask 5)).toNat = preCnt mask 6 :=
    add_cnt8_toNat _ _ (preCnt mask 5) (cntAt mask 5) t4 rfl
      (by have := preCnt_le4 mask hle 5 (by omega); have := hle 5 (by omega); omega)
  have t6 : (cnt8 (getByte8 mask 0) + cnt8 (getByte8 mask 1) + cnt8 (getByte8 mask 2) + cnt8 (getByte8 mask 3) + cnt8 (getByte8 mask 4) + cnt8 (getByte8 mask 5) + cnt8 (getByte8 mask 6)).toNat = preCnt mask 7 :=
    add_cnt8_toNat _ _ (preCnt mask 6) (cntAt mask 6) t5 rfl
      (by have := preCnt_le4 mask hle 6 (by omega); have := hle 6 (by omega); omega)
  have t7 : (cnt8 (getByte8 mask 0) + cnt8 (getByte8 mask 1) + cnt8 (getByte8 mask 2) + cnt8 (getByte8 mask 3) + cnt8 (getByte8 mask 4) + cnt8 (getByte8 mask 5) + cnt8 (getByte8 mask 6) + cnt8 (getByte8 mask 7)).toNat = preCnt mask 8 :=
    add_cnt8_toNat _ _ (preCnt mask 7) (cntAt mask 7) t6 rfl
      (by have := preCnt_le4 mask hle 7 (by omega); have := hle 7 (by omega); omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f0]; exact zext8_ofNat _ _ (by rw [popcntWord, g0]; exact t0)
  · rw [f1]; exact zext8_ofNat _ _ (by rw [popcntWord, g1]; exact t1)
  · rw [f2]; exact zext8_ofNat _ _ (by rw [popcntWord, g2]; exact t2)
  · rw [f3]; exact zext8_ofNat _ _ (by rw [popcntWord, g3]; exact t3)
  · rw [f4]; exact zext8_ofNat _ _ (by rw [popcntWord, g4]; exact t4)
  · rw [f5]; exact zext8_ofNat _ _ (by rw [popcntWord, g5]; exact t5)
  · rw [f6]; exact zext8_ofNat _ _ (by rw [popcntWord, g6]; exact t6)
  · rw [f7]; exact zext8_ofNat _ _ (by rw [popcntWord, g7]; exact t7)

/-- Advancing the output pointer by `fld` words. -/
theorem x2_step (outBase : BitVec 64) (w p c : Nat) (fld : BitVec 64)
    (hf : fld = BitVec.ofNat 64 c) :
    outBase + BitVec.ofNat 64 (4 * (w + p)) + fld <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (w + (p + c))) := by
  subst hf
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-! ## Lane values written by the two paths -/

private theorem segAt_getElem? (mask : BitVec 64) (baseIdx : BitVec 32) (k j : Nat)
    (hj : j < cntAt mask k) :
    (segAt mask baseIdx k)[j]? =
      some (baseIdx + BitVec.ofNat 32 ((bitsOfByte (byteAt mask k))[j]'hj + k * 8)) := by
  unfold segAt
  rw [List.getElem?_map, List.getElem?_eq_getElem hj]
  rfl

/-- One fast-path store: byte `k` of `mask` (with at most 4 set bits) looked up in LUT copy `c`
    and offset by `off`, where `BitVec.ofNat 32 (8 * c) + off = baseIdx + BitVec.ofNat 32 (k * 8)`. -/
theorem FlatInv.fast_step {arr0 arr : Nat → BitVec 32} {written : Nat} {mask : BitVec 64}
    {baseIdx off : BitVec 32} {k c idx : Nat}
    (h : FlatInv arr0 arr written (segsUpTo mask baseIdx k))
    (hle : cntAt mask k ≤ 4) (hc : c < 4)
    (hidx : idx = c * 1024 + (byteAt mask k).toNat * 4)
    (hoff : BitVec.ofNat 32 (8 * c) + off = baseIdx + BitVec.ofNat 32 (k * 8)) :
    FlatInv arr0
      (writeN arr (written + preCnt mask k) 4
        (laneOf (add4s (lane4 stage1LutWord idx) (splat32 off))))
      written (segsUpTo mask baseIdx (k + 1)) := by
  subst hidx
  refine h.step 4 _ hle fun j hj => ?_
  have hj4 : j < 4 := by omega
  rw [segAt_getElem? mask baseIdx k j hj, laneOf_add4s _ _ _ hj4, laneOf_lane4 _ _ _ hj4,
    laneOf_splat32 _ _ hj4,
    stage1LutWord_fast_eq ⟨c, hc⟩ (byteAt mask k) ⟨j, hj4⟩ hj]
  congr 1
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc, hoff,
    ← BitVec.add_assoc, BitVec.add_comm baseIdx, BitVec.add_assoc]

/-- One dense-path store pair: byte `k` of `mask` looked up in the dense LUT and offset by
    `off = baseIdx + BitVec.ofNat 32 (k * 8)`. -/
theorem FlatInv.dense_step {arr0 arr : Nat → BitVec 32} {written : Nat} {mask : BitVec 64}
    {baseIdx off : BitVec 32} {k : Nat}
    (h : FlatInv arr0 arr written (segsUpTo mask baseIdx k))
    (hoff : off = baseIdx + BitVec.ofNat 32 (k * 8)) :
    FlatInv arr0
      (writeN (writeN arr (written + preCnt mask k) 4
          (laneOf (add4s (lane4 stage1LutWord (4096 + (byteAt mask k).toNat * 8))
            (splat32 off))))
        (written + preCnt mask k + 4) 4
        (laneOf (add4s (lane4 stage1LutWord (4096 + (byteAt mask k).toNat * 8 + 4))
          (splat32 off))))
      written (segsUpTo mask baseIdx (k + 1)) := by
  rw [writeN_4_4]
  refine h.step 8 _ (cntAt_le_8 mask k) fun j hj => ?_
  have hj8 : j < 8 := Nat.lt_of_lt_of_le hj (cntAt_le_8 mask k)
  rw [segAt_getElem? mask baseIdx k j hj]
  have hlut := stage1LutWord_dense_eq (byteAt mask k) ⟨j, hj8⟩ hj
  by_cases hj4 : j < 4
  · simp only [hj4, ↓reduceIte]
    rw [laneOf_add4s _ _ _ hj4, laneOf_lane4 _ _ _ hj4, laneOf_splat32 _ _ hj4, hlut]
    congr 1
    rw [hoff, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm baseIdx, BitVec.add_assoc]
  · have hj4' : j - 4 < 4 := by omega
    have hidx : 4096 + (byteAt mask k).toNat * 8 + 4 + (j - 4) =
        4096 + (byteAt mask k).toNat * 8 + j := by omega
    simp only [hj4, ↓reduceIte]
    rw [laneOf_add4s _ _ _ hj4', laneOf_lane4 _ _ _ hj4', laneOf_splat32 _ _ hj4', hidx, hlut]
    congr 1
    rw [hoff, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm baseIdx, BitVec.add_assoc]

/-- Reading off the final postcondition from the invariant after all 8 bytes. -/
theorem FlatInv.final {arr0 arr : Nat → BitVec 32} {written : Nat} {mask : BitVec 64}
    {baseIdx : BitVec 32} (h : FlatInv arr0 arr written (segsUpTo mask baseIdx 8)) :
    (∀ i, i < written → arr i = arr0 i) ∧
    (∀ j (hj : j < (bitsOfU64 mask).length),
      arr (written + j) = baseIdx + BitVec.ofNat 32 ((bitsOfU64 mask)[j])) := by
  refine ⟨h.1, fun j hj => ?_⟩
  have h2 := h.2 j (by rw [segsUpTo_length, ← bitsOfU64_length]; exact hj)
  rw [segsUpTo_eight, List.getElem?_map, List.getElem?_eq_getElem hj] at h2
  exact (Option.some.inj h2).symm

private theorem bv32_fast_lo (baseIdx : BitVec 32) (c : Nat) :
    BitVec.ofNat 32 (8 * c) + baseIdx = baseIdx + BitVec.ofNat 32 (c * 8) := by
  rw [BitVec.add_comm, Nat.mul_comm]

private theorem bv32_fast_hi (baseIdx : BitVec 32) (c : Nat) :
    BitVec.ofNat 32 (8 * c) + (baseIdx + 32#32) = baseIdx + BitVec.ofNat 32 ((c + 4) * 8) := by
  rw [← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 32 (8 * c)) baseIdx, BitVec.add_assoc]
  congr 1
  show BitVec.ofNat 32 (8 * c) + BitVec.ofNat 32 32 = BitVec.ofNat 32 ((c + 4) * 8)
  rw [← BitVec.ofNat_add]
  congr 1; omega

/-- Scalar 9-op SWAR per-byte popcount agrees with `popcntWord`. -/
theorem swarBytePopcnt_eq_popcntWord (mask : BitVec 64) :
    swarBytePopcnt mask = popcntWord mask :=
  swarBytePopcnt_eq_packBytes8 mask

private theorem swar_popcnt_eq_popcntWord (mask : BitVec 64) :
    ((mask - (mask >>> 1 &&& 0x5555555555555555#64) &&& 0x3333333333333333#64) +
      ((mask - (mask >>> 1 &&& 0x5555555555555555#64)) >>> 2 &&& 0x3333333333333333#64) +
      ((mask - (mask >>> 1 &&& 0x5555555555555555#64) &&& 0x3333333333333333#64) +
      ((mask - (mask >>> 1 &&& 0x5555555555555555#64)) >>> 2 &&& 0x3333333333333333#64)) >>> 4 &&&
      0x0f0f0f0f0f0f0f0f#64) = popcntWord mask :=
  swarBytePopcnt_eq_popcntWord mask

private theorem trunc64_zext128 (x : BitVec 64) :
    BitVec.truncate 64 (BitVec.zeroExtend 128 x) = x := by
  bv_decide

private theorem cnt8_le8 (m : BitVec 8) : cnt8 m ≤ 8#8 := by
  rw [BitVec.le_def, cnt8_toNat]; exact bytePopcnt_le_8 m

private theorem le4_of_cnt8 (m : BitVec 8) (h : cnt8 m ≤ 4#8) : bytePopcnt m ≤ 4 := by
  have := BitVec.le_def.mp h
  rw [cnt8_toNat] at this
  exact this

/-! ## Registers preserved by each Stage 1B flatten site -/

/-- `nobs_flatten` and `bs_flatten` leave `x0, x1, x16, x18..x30`, `sp`, `v8..v15`, and
    `v24..v31` unchanged. -/
def Stage1BPreserved (s sf : State) : Prop :=
  sf.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
  sf.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
  sf.readReg64 (.gpr 16#5) = s.readReg64 (.gpr 16#5) ∧
  sf.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5) ∧
  sf.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) ∧
  sf.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) ∧
  sf.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) ∧
  sf.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 22#5) ∧
  sf.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 23#5) ∧
  sf.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 24#5) ∧
  sf.readReg64 (.gpr 25#5) = s.readReg64 (.gpr 25#5) ∧
  sf.readReg64 (.gpr 26#5) = s.readReg64 (.gpr 26#5) ∧
  sf.readReg64 (.gpr 27#5) = s.readReg64 (.gpr 27#5) ∧
  sf.readReg64 (.gpr 28#5) = s.readReg64 (.gpr 28#5) ∧
  sf.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) ∧
  sf.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) ∧
  sf.readReg64 .sp = s.readReg64 .sp ∧
  sf.readVReg128 8#5 = s.readVReg128 8#5 ∧
  sf.readVReg128 9#5 = s.readVReg128 9#5 ∧
  sf.readVReg128 10#5 = s.readVReg128 10#5 ∧
  sf.readVReg128 11#5 = s.readVReg128 11#5 ∧
  sf.readVReg128 12#5 = s.readVReg128 12#5 ∧
  sf.readVReg128 13#5 = s.readVReg128 13#5 ∧
  sf.readVReg128 14#5 = s.readVReg128 14#5 ∧
  sf.readVReg128 15#5 = s.readVReg128 15#5 ∧
  sf.readVReg128 24#5 = s.readVReg128 24#5 ∧
  sf.readVReg128 25#5 = s.readVReg128 25#5 ∧
  sf.readVReg128 26#5 = s.readVReg128 26#5 ∧
  sf.readVReg128 27#5 = s.readVReg128 27#5 ∧
  sf.readVReg128 28#5 = s.readVReg128 28#5 ∧
  sf.readVReg128 29#5 = s.readVReg128 29#5 ∧
  sf.readVReg128 30#5 = s.readVReg128 30#5 ∧
  sf.readVReg128 31#5 = s.readVReg128 31#5

theorem Stage1BPreserved.trans {s sm sf : State} (h1 : Stage1BPreserved s sm)
    (h2 : Stage1BPreserved sm sf) : Stage1BPreserved s sf := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32⟩ := h1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32⟩ := h2
  exact ⟨b0.trans a0, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17, b18.trans a18, b19.trans a19, b20.trans a20, b21.trans a21, b22.trans a22, b23.trans a23, b24.trans a24, b25.trans a25, b26.trans a26, b27.trans a27, b28.trans a28, b29.trans a29, b30.trans a30, b31.trans a31, b32.trans a32⟩

/-- `utf8_flatten_gt8` leaves `x0, x1, x16, x18..x30`, `sp`, `v8..v13`, and `v24..v31` unchanged
    (`v14`/`v15` are materialized from `w26`). -/
def Utf8FlattenPreserved (s sf : State) : Prop :=
  sf.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) ∧
  sf.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) ∧
  sf.readReg64 (.gpr 16#5) = s.readReg64 (.gpr 16#5) ∧
  sf.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5) ∧
  sf.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) ∧
  sf.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) ∧
  sf.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) ∧
  sf.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 22#5) ∧
  sf.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 23#5) ∧
  sf.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 24#5) ∧
  sf.readReg64 (.gpr 25#5) = s.readReg64 (.gpr 25#5) ∧
  sf.readReg64 (.gpr 26#5) = s.readReg64 (.gpr 26#5) ∧
  sf.readReg64 (.gpr 27#5) = s.readReg64 (.gpr 27#5) ∧
  sf.readReg64 (.gpr 28#5) = s.readReg64 (.gpr 28#5) ∧
  sf.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) ∧
  sf.readReg64 (.gpr 30#5) = s.readReg64 (.gpr 30#5) ∧
  sf.readReg64 .sp = s.readReg64 .sp ∧
  sf.readVReg128 8#5 = s.readVReg128 8#5 ∧
  sf.readVReg128 9#5 = s.readVReg128 9#5 ∧
  sf.readVReg128 10#5 = s.readVReg128 10#5 ∧
  sf.readVReg128 11#5 = s.readVReg128 11#5 ∧
  sf.readVReg128 12#5 = s.readVReg128 12#5 ∧
  sf.readVReg128 13#5 = s.readVReg128 13#5 ∧
  sf.readVReg128 24#5 = s.readVReg128 24#5 ∧
  sf.readVReg128 25#5 = s.readVReg128 25#5 ∧
  sf.readVReg128 26#5 = s.readVReg128 26#5 ∧
  sf.readVReg128 27#5 = s.readVReg128 27#5 ∧
  sf.readVReg128 28#5 = s.readVReg128 28#5 ∧
  sf.readVReg128 29#5 = s.readVReg128 29#5 ∧
  sf.readVReg128 30#5 = s.readVReg128 30#5 ∧
  sf.readVReg128 31#5 = s.readVReg128 31#5

theorem Utf8FlattenPreserved.trans {s sm sf : State} (h1 : Utf8FlattenPreserved s sm)
    (h2 : Utf8FlattenPreserved sm sf) : Utf8FlattenPreserved s sf := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30⟩ := h1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30⟩ := h2
  exact ⟨b0.trans a0, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6, b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12, b13.trans a13, b14.trans a14, b15.trans a15, b16.trans a16, b17.trans a17, b18.trans a18, b19.trans a19, b20.trans a20, b21.trans a21, b22.trans a22, b23.trans a23, b24.trans a24, b25.trans a25, b26.trans a26, b27.trans a27, b28.trans a28, b29.trans a29, b30.trans a30⟩

/-- `drain_dense` leaves `x14, x16, x18, x19, x22, x24, x28`, `sp`, `v12..v15` unchanged. -/
def DrainPreserved (s sf : State) : Prop :=
  sf.readReg64 (.gpr 14#5) = s.readReg64 (.gpr 14#5) ∧
  sf.readReg64 (.gpr 16#5) = s.readReg64 (.gpr 16#5) ∧
  sf.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5) ∧
  sf.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) ∧
  sf.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 22#5) ∧
  sf.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 24#5) ∧
  sf.readReg64 (.gpr 28#5) = s.readReg64 (.gpr 28#5) ∧
  sf.readReg64 .sp = s.readReg64 .sp ∧
  sf.readVReg128 12#5 = s.readVReg128 12#5 ∧
  sf.readVReg128 13#5 = s.readVReg128 13#5 ∧
  sf.readVReg128 14#5 = s.readVReg128 14#5 ∧
  sf.readVReg128 15#5 = s.readVReg128 15#5

theorem x2_step0 (outBase : BitVec 64) (w c : Nat) :
    outBase + BitVec.ofNat 64 (4 * w) + BitVec.ofNat 64 c <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (w + c)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem preCnt_mono (mask : BitVec 64) {a b : Nat} (h : a ≤ b) : preCnt mask a ≤ preCnt mask b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases hab : a = b + 1
    · subst hab; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem and4_of {A B C D : Prop} (h : A ∧ B) (c : C) (d : D) : A ∧ B ∧ C ∧ D :=
  ⟨h.1, h.2, c, d⟩

/-! ## Stage 1B specifications -/

/-- Common postcondition of all 4 Stage 1B flatten sites: the LUT is unchanged, the output buffer
    holds `baseIdx + BitVec.ofNat 32 b` for every set bit `b` of `mask` (ascending) starting at
    word `written`, earlier words are untouched, `x2` points just past the new words, and
    `pres s sf` holds. -/
def FlattenPost (pres : State → State → Prop) (s : State) (lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) :
    State → SepProp → Prop :=
  fun sf Pf => ∃ arr' : Nat → BitVec 32,
    Pf = (stage1LutMem lutBase ∗ u32Buf outBase cap arr') ∧
    (∀ i, i < written → arr' i = arr i) ∧
    (∀ j (hj : j < (bitsOfU64 mask).length),
      arr' (written + j) = baseIdx + BitVec.ofNat 32 ((bitsOfU64 mask)[j])) ∧
    sf.readReg64 (.gpr 2#5) =
      outBase + BitVec.ofNat 64 (4 * (written + (bitsOfU64 mask).length)) ∧
    pres s sf

theorem FlattenPost.rebase {pres : State → State → Prop}
    (htrans : ∀ {a b c}, pres a b → pres b c → pres a c)
    {s s' : State} {lutBase outBase mask : BitVec 64}
    {baseIdx : BitVec 32} {written cap : Nat} {arr : Nat → BitVec 32} (h : pres s s')
    {sf : State} {Pf : SepProp}
    (hp : FlattenPost pres s' lutBase outBase mask baseIdx written cap arr sf Pf) :
    FlattenPost pres s lutBase outBase mask baseIdx written cap arr sf Pf := by
  obtain ⟨arr', h1, h2, h3, h4, h5⟩ := hp
  exact ⟨arr', h1, h2, h3, h4, htrans h h5⟩

/- BEGIN GENERATED FLATTEN SPECS -/

/-- Dense path (`base + Stage1Labels.nobs_flatten_dense` to `base + Stage1Labels.nobs_flatten_done`):
    the interleaved 8 KB LUT, correct for every `mask`. -/
theorem nobs_flatten_dense_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + Stage1Labels.nobs_flatten_dense)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx11 : s.readReg64 (.gpr 11#5) = popcntWord mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.nobs_flatten_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost Stage1BPreserved s lutBase outBase mask baseIdx written cap arr) := by
  have hlen := bitsOfU64_length mask
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := popcnt_fields mask
  have e0 : outBase + BitVec.ofNat 64 (4 * written) =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl
  have e1 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) +
      BitVec.ofNat 64 (cntAt mask 0) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 1)) :=
    x2_step outBase written (preCnt mask 0) (cntAt mask 0) _ rfl
  have e2 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 1)) +
      BitVec.ofNat 64 (cntAt mask 1) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 2)) :=
    x2_step outBase written (preCnt mask 1) (cntAt mask 1) _ rfl
  have e3 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 2)) +
      BitVec.ofNat 64 (cntAt mask 2) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 3)) :=
    x2_step outBase written (preCnt mask 2) (cntAt mask 2) _ rfl
  have e4 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 3)) +
      BitVec.ofNat 64 (cntAt mask 3) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 4)) :=
    x2_step outBase written (preCnt mask 3) (cntAt mask 3) _ rfl
  have e5 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 4)) +
      BitVec.ofNat 64 (cntAt mask 4) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 5)) :=
    x2_step outBase written (preCnt mask 4) (cntAt mask 4) _ rfl
  have e6 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 5)) +
      BitVec.ofNat 64 (cntAt mask 5) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 6)) :=
    x2_step outBase written (preCnt mask 5) (cntAt mask 5) _ rfl
  have e7 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 6)) +
      BitVec.ofNat 64 (cntAt mask 6) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 7)) :=
    x2_step outBase written (preCnt mask 6) (cntAt mask 6) _ rfl
  have e8 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 7)) +
      BitVec.ofNat 64 (cntAt mask 7) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 8)) :=
    x2_step outBase written (preCnt mask 7) (cntAt mask 7) _ rfl
  have hf_420 := stage1_fetch base stage1_decode_0x420
  have hf_42c := stage1_fetch base stage1_decode_0x42c
  have hf_430 := stage1_fetch base stage1_decode_0x430
  have hf_444 := stage1_fetch base stage1_decode_0x444
  have hf_448 := stage1_fetch base stage1_decode_0x448
  have hf_450 := stage1_fetch base stage1_decode_0x450
  have hf_454 := stage1_fetch base stage1_decode_0x454
  have hf_468 := stage1_fetch base stage1_decode_0x468
  have hf_46c := stage1_fetch base stage1_decode_0x46c
  have hf_474 := stage1_fetch base stage1_decode_0x474
  have hf_478 := stage1_fetch base stage1_decode_0x478
  have hf_48c := stage1_fetch base stage1_decode_0x48c
  have hf_490 := stage1_fetch base stage1_decode_0x490
  have hf_498 := stage1_fetch base stage1_decode_0x498
  have hf_49c := stage1_fetch base stage1_decode_0x49c
  have hf_4b0 := stage1_fetch base stage1_decode_0x4b0
  have hf_4b4 := stage1_fetch base stage1_decode_0x4b4
  have hf_4bc := stage1_fetch base stage1_decode_0x4bc
  have hf_4c0 := stage1_fetch base stage1_decode_0x4c0
  have hf_4d4 := stage1_fetch base stage1_decode_0x4d4
  have hf_4d8 := stage1_fetch base stage1_decode_0x4d8
  have hf_4e0 := stage1_fetch base stage1_decode_0x4e0
  have hf_4e4 := stage1_fetch base stage1_decode_0x4e4
  have hf_4f8 := stage1_fetch base stage1_decode_0x4f8
  have hf_4fc := stage1_fetch base stage1_decode_0x4fc
  have hf_504 := stage1_fetch base stage1_decode_0x504
  have hf_508 := stage1_fetch base stage1_decode_0x508
  have hf_51c := stage1_fetch base stage1_decode_0x51c
  have hf_520 := stage1_fetch base stage1_decode_0x520
  have hf_528 := stage1_fetch base stage1_decode_0x528
  have hf_52c := stage1_fetch base stage1_decode_0x52c
  have hf_540 := stage1_fetch base stage1_decode_0x540
  have hf_544 := stage1_fetch base stage1_decode_0x544
  have hf_548 := stage1_fetch base stage1_decode_0x548
  wp_sym_steps 1
  refine step_mov16b (pc' := base + 0x428#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x424) (by wp_norm_lhs) (by pc4) ?_
  refine step_movi4s_8 (pc' := base + 0x42c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x428) (by pc4) ?_
  -- byte 0
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x438#64) (m := mask &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x434)
    (by wp_norm_lhs) hm0 (byteAt mask 0).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x43c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x438) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x440#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x43c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x444#64) (written + preCnt mask 0) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x440)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 0 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem0
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x450#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x44c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 1
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x45c#64) (m := mask >>> 8 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x458)
    (by wp_norm_lhs) hm1 (byteAt mask 1).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x460#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x45c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x464#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x460) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x468#64) (written + preCnt mask 1) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x464)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 1 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem1
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x474#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x470) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 2
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x480#64) (m := mask >>> 16 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x47c)
    (by wp_norm_lhs) hm2 (byteAt mask 2).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x484#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x480) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x488#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x484) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x48c#64) (written + preCnt mask 2) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x488)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 2 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem2
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x498#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x494) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 3
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x4a4#64) (m := mask >>> 24 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4a0)
    (by wp_norm_lhs) hm3 (byteAt mask 3).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x4a8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4a4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x4ac#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4a8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x4b0#64) (written + preCnt mask 3) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4ac)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 3 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem3
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x4bc#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4b8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 4
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x4c8#64) (m := mask >>> 32 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4c4)
    (by wp_norm_lhs) hm4 (byteAt mask 4).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x4cc#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4c8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x4d0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4cc) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x4d4#64) (written + preCnt mask 4) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4d0)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 4 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem4
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x4e0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4dc) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 5
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x4ec#64) (m := mask >>> 40 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4e8)
    (by wp_norm_lhs) hm5 (byteAt mask 5).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x4f0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4ec) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x4f4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4f0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x4f8#64) (written + preCnt mask 5) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x4f4)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 5 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem5
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x504#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x500) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 6
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x510#64) (m := mask >>> 48 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x50c)
    (by wp_norm_lhs) hm6 (byteAt mask 6).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x514#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x510) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x518#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x514) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x51c#64) (written + preCnt mask 6) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x518)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 6 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem6
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x528#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x524) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 7
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x534#64) (m := mask >>> 56) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x530)
    (by wp_norm_lhs) hm7 (byteAt mask 7).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x538#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x534) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x53c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x538) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x540#64) (written + preCnt mask 7) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x53c)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 7 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem7
  wp_sym_steps 3
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ?_
  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩
  · simp only [add4s_splat32, BitVec.add_assoc]
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ (BitVec.add_zero _).symm
    exact FlatInv.init arr written
  · rw [hlen]; wp_norm_lhs
  · unfold Stage1BPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hv14]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
/-- Fast path (`base + Stage1Labels.nobs_flatten_fast` to `base + Stage1Labels.nobs_flatten_done`):
    SWAR `MUL` prefix sums and the 4-copy LUT, correct when every byte of `mask` has at most
    4 set bits. -/
theorem nobs_flatten_fast_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + Stage1Labels.nobs_flatten_fast)
    (hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx11 : s.readReg64 (.gpr 11#5) = popcntWord mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hv15 : s.readVReg128 15#5 = splat32 (baseIdx + 32#32))
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)
    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)
    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)
    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)
    (hx29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64)
    :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.nobs_flatten_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost Stage1BPreserved s lutBase outBase mask baseIdx written cap arr) := by
  have hle' : ∀ k, k < 8 → cntAt mask k ≤ 4 := fun k hk => hle ⟨k, hk⟩
  have hlen := bitsOfU64_length mask
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8⟩ := prefix_fields mask hle'
  have b0 : lutBase + BitVec.ofNat 64 (4096 * 0) = lutBase := BitVec.add_zero _
  have b1 : lutBase + BitVec.ofNat 64 (4096 * 1) = lutBase + 4096#64 := rfl
  have b2 : lutBase + BitVec.ofNat 64 (4096 * 2) = lutBase + 8192#64 := rfl
  have b3 : lutBase + BitVec.ofNat 64 (4096 * 3) = lutBase + 12288#64 := rfl
  have e0 : outBase + BitVec.ofNat 64 (4 * written) =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl
  have e1 := x2_step0 outBase written (preCnt mask 1)
  have e2 := x2_step0 outBase written (preCnt mask 2)
  have e3 := x2_step0 outBase written (preCnt mask 3)
  have e4 := x2_step0 outBase written (preCnt mask 4)
  have e5 := x2_step0 outBase written (preCnt mask 5)
  have e6 := x2_step0 outBase written (preCnt mask 6)
  have e7 := x2_step0 outBase written (preCnt mask 7)
  have e8 := x2_step0 outBase written (preCnt mask 8)
  have hf_308 := stage1_fetch base stage1_decode_0x308
  have hf_30c := stage1_fetch base stage1_decode_0x30c
  have hf_310 := stage1_fetch base stage1_decode_0x310
  have hf_314 := stage1_fetch base stage1_decode_0x314
  have hf_318 := stage1_fetch base stage1_decode_0x318
  have hf_31c := stage1_fetch base stage1_decode_0x31c
  have hf_320 := stage1_fetch base stage1_decode_0x320
  have hf_324 := stage1_fetch base stage1_decode_0x324
  have hf_328 := stage1_fetch base stage1_decode_0x328
  have hf_36c := stage1_fetch base stage1_decode_0x36c
  have hf_370 := stage1_fetch base stage1_decode_0x370
  have hf_374 := stage1_fetch base stage1_decode_0x374
  have hf_378 := stage1_fetch base stage1_decode_0x378
  have hf_37c := stage1_fetch base stage1_decode_0x37c
  have hf_380 := stage1_fetch base stage1_decode_0x380
  have hf_384 := stage1_fetch base stage1_decode_0x384
  have hf_388 := stage1_fetch base stage1_decode_0x388
  have hf_38c := stage1_fetch base stage1_decode_0x38c
  have hf_390 := stage1_fetch base stage1_decode_0x390
  have hf_394 := stage1_fetch base stage1_decode_0x394
  have hf_398 := stage1_fetch base stage1_decode_0x398
  have hf_39c := stage1_fetch base stage1_decode_0x39c
  have hf_3a0 := stage1_fetch base stage1_decode_0x3a0
  have hf_3a4 := stage1_fetch base stage1_decode_0x3a4
  have hf_3c8 := stage1_fetch base stage1_decode_0x3c8
  wp_sym_steps 9
  refine step_lut_ldr (pc' := base + 0x330#64) (m := mask &&& 255#64) (idx := (byteAt mask 0).toNat * 4) 0
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x32c) (by rw [b0]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm0 (byteAt mask 0).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x334#64) (m := mask >>> 8 &&& 255#64) (idx := 1024 + (byteAt mask 1).toNat * 4) 1
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x330) (by rw [b1]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm1 (byteAt mask 1).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x338#64) (m := mask >>> 16 &&& 255#64) (idx := 2048 + (byteAt mask 2).toNat * 4) 2
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x334) (by rw [b2]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm2 (byteAt mask 2).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x33c#64) (m := mask >>> 24 &&& 255#64) (idx := 3072 + (byteAt mask 3).toNat * 4) 3
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x338) (by rw [b3]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm3 (byteAt mask 3).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x340#64) (m := mask >>> 32 &&& 255#64) (idx := (byteAt mask 4).toNat * 4) 0
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x33c) (by rw [b0]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm4 (byteAt mask 4).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x344#64) (m := mask >>> 40 &&& 255#64) (idx := 1024 + (byteAt mask 5).toNat * 4) 1
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x340) (by rw [b1]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm5 (byteAt mask 5).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x348#64) (m := mask >>> 48 &&& 255#64) (idx := 2048 + (byteAt mask 6).toNat * 4) 2
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x344) (by rw [b2]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm6 (byteAt mask 6).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x34c#64) (m := mask >>> 56) (idx := 3072 + (byteAt mask 7).toNat * 4) 3
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x348) (by rw [b3]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm7 (byteAt mask 7).isLt (by omega) (by pc4) ?_
  refine step_add4s (pc' := base + 0x350#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x34c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x354#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x350) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x358#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x354) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x35c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x358) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x360#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x35c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x364#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x360) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x368#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x364) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x36c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x368) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  wp_sym_steps 15
  refine step_out_str (pc' := base + 0x3ac#64) (written + preCnt mask 0) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x3a8)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 0 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem0
  refine step_out_str (pc' := base + 0x3b0#64) (written + preCnt mask 1) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x3ac)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 1 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem1
  refine step_out_str (pc' := base + 0x3b4#64) (written + preCnt mask 2) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x3b0)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 2 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem2
  refine step_out_str (pc' := base + 0x3b8#64) (written + preCnt mask 3) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x3b4)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 3 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem3
  refine step_out_str (pc' := base + 0x3bc#64) (written + preCnt mask 4) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x3b8)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 4 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem4
  refine step_out_str (pc' := base + 0x3c0#64) (written + preCnt mask 5) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x3bc)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 5 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem5
  refine step_out_str (pc' := base + 0x3c4#64) (written + preCnt mask 6) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x3c0)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 6 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem6
  refine step_out_str (pc' := base + 0x3c8#64) (written + preCnt mask 7) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x3c4)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 7 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem7
  wp_sym_steps 1
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ?_
  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩
  · refine FlatInv.fast_step (c := 3) ?_ (hle' 7 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 3)
    refine FlatInv.fast_step (c := 2) ?_ (hle' 6 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 2)
    refine FlatInv.fast_step (c := 1) ?_ (hle' 5 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 1)
    refine FlatInv.fast_step (c := 0) ?_ (hle' 4 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 0)
    refine FlatInv.fast_step (c := 3) ?_ (hle' 3 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 3)
    refine FlatInv.fast_step (c := 2) ?_ (hle' 2 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 2)
    refine FlatInv.fast_step (c := 1) ?_ (hle' 1 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 1)
    refine FlatInv.fast_step (c := 0) ?_ (hle' 0 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 0)
    exact FlatInv.init arr written
  · rw [hlen]; wp_norm_lhs
  · unfold Stage1BPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx20]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx27]; wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · rw [hx29]; wp_norm_lhs
    · rw [hx30]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hv14]; wp_norm_lhs
    · rw [hv15]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
/-- Full Stage 1B flatten (`base + 0x2d8#64` to `base + Stage1Labels.nobs_flatten_done`):
    9-op SWAR per-byte popcount, SWAR `≤ 4` dispatch, then the fast or dense flatten path. -/
theorem nobs_flatten_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + 0x2d8#64)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hv15 : s.readVReg128 15#5 = splat32 (baseIdx + 32#32))
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)
    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)
    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)
    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)
    (hx29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x0303030303030303#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.nobs_flatten_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost Stage1BPreserved s lutBase outBase mask baseIdx written cap arr) := by
  have hf_2d8 := stage1_fetch base stage1_decode_0x2d8
  have hf_2dc := stage1_fetch base stage1_decode_0x2dc
  have hf_2e0 := stage1_fetch base stage1_decode_0x2e0
  have hf_2e4 := stage1_fetch base stage1_decode_0x2e4
  have hf_2e8 := stage1_fetch base stage1_decode_0x2e8
  have hf_2ec := stage1_fetch base stage1_decode_0x2ec
  have hf_2f0 := stage1_fetch base stage1_decode_0x2f0
  have hf_2f4 := stage1_fetch base stage1_decode_0x2f4
  have hf_2f8 := stage1_fetch base stage1_decode_0x2f8
  have hf_2fc := stage1_fetch base stage1_decode_0x2fc
  have hf_300 := stage1_fetch base stage1_decode_0x300
  have hf_304 := stage1_fetch base stage1_decode_0x304
  wp_sym_steps 9
  rw [swar_popcnt_eq_popcntWord]
  wp_sym_steps 3
  have hsw := swar_le4_check_iff (cnt8 (getByte8 mask 0)) (cnt8 (getByte8 mask 1))
    (cnt8 (getByte8 mask 2)) (cnt8 (getByte8 mask 3)) (cnt8 (getByte8 mask 4))
    (cnt8 (getByte8 mask 5)) (cnt8 (getByte8 mask 6)) (cnt8 (getByte8 mask 7))
    (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _)
  refine SepWP.ite (State.pc_setPC _ _) (fun _ => ?_) (fun hc => ?_)
  · refine SepWP.mono (nobs_flatten_dense_spec base lutBase outBase mask baseIdx written cap arr _
      (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) hcap (by wp_norm_lhs) (by wp_norm_lhs)) ?_
    intro sf Pf _ _ hp
    refine FlattenPost.rebase (pres := Stage1BPreserved) (fun h1 h2 => h1.trans h2) ?_ hp
    unfold Stage1BPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx20]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx25]; wp_norm_lhs
    · wp_norm_lhs
    · rw [hx27]; wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · rw [hx29]; wp_norm_lhs
    · rw [hx30]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hv14]; wp_norm_lhs
    · rw [hv15]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
  · have hz := hsw.symm.trans (Decidable.not_not.mp hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hz
    have hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4 := by
      intro k
      match k with
      | ⟨0, _⟩ => exact le4_of_cnt8 _ h0
      | ⟨1, _⟩ => exact le4_of_cnt8 _ h1
      | ⟨2, _⟩ => exact le4_of_cnt8 _ h2
      | ⟨3, _⟩ => exact le4_of_cnt8 _ h3
      | ⟨4, _⟩ => exact le4_of_cnt8 _ h4
      | ⟨5, _⟩ => exact le4_of_cnt8 _ h5
      | ⟨6, _⟩ => exact le4_of_cnt8 _ h6
      | ⟨7, _⟩ => exact le4_of_cnt8 _ h7
      | ⟨n + 8, h⟩ => omega
    refine SepWP.mono (nobs_flatten_fast_spec base lutBase outBase mask baseIdx written cap arr _
      (by wp_norm_lhs) (by wp_norm_lhs) hle (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) hcap (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)) ?_
    intro sf Pf _ _ hp
    refine FlattenPost.rebase (pres := Stage1BPreserved) (fun h1 h2 => h1.trans h2) ?_ hp
    unfold Stage1BPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx20]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx25]; wp_norm_lhs
    · wp_norm_lhs
    · rw [hx27]; wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · rw [hx29]; wp_norm_lhs
    · rw [hx30]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hv14]; wp_norm_lhs
    · rw [hv15]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
/-- Dense path (`base + Stage1Labels.bs_flatten_dense` to `base + Stage1Labels.bs_flatten_done`):
    the interleaved 8 KB LUT, correct for every `mask`. -/
theorem bs_flatten_dense_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + Stage1Labels.bs_flatten_dense)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx11 : s.readReg64 (.gpr 11#5) = popcntWord mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_flatten_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost Stage1BPreserved s lutBase outBase mask baseIdx written cap arr) := by
  have hlen := bitsOfU64_length mask
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := popcnt_fields mask
  have e0 : outBase + BitVec.ofNat 64 (4 * written) =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl
  have e1 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) +
      BitVec.ofNat 64 (cntAt mask 0) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 1)) :=
    x2_step outBase written (preCnt mask 0) (cntAt mask 0) _ rfl
  have e2 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 1)) +
      BitVec.ofNat 64 (cntAt mask 1) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 2)) :=
    x2_step outBase written (preCnt mask 1) (cntAt mask 1) _ rfl
  have e3 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 2)) +
      BitVec.ofNat 64 (cntAt mask 2) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 3)) :=
    x2_step outBase written (preCnt mask 2) (cntAt mask 2) _ rfl
  have e4 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 3)) +
      BitVec.ofNat 64 (cntAt mask 3) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 4)) :=
    x2_step outBase written (preCnt mask 3) (cntAt mask 3) _ rfl
  have e5 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 4)) +
      BitVec.ofNat 64 (cntAt mask 4) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 5)) :=
    x2_step outBase written (preCnt mask 4) (cntAt mask 4) _ rfl
  have e6 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 5)) +
      BitVec.ofNat 64 (cntAt mask 5) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 6)) :=
    x2_step outBase written (preCnt mask 5) (cntAt mask 5) _ rfl
  have e7 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 6)) +
      BitVec.ofNat 64 (cntAt mask 6) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 7)) :=
    x2_step outBase written (preCnt mask 6) (cntAt mask 6) _ rfl
  have e8 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 7)) +
      BitVec.ofNat 64 (cntAt mask 7) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 8)) :=
    x2_step outBase written (preCnt mask 7) (cntAt mask 7) _ rfl
  have hf_ef8 := stage1_fetch base stage1_decode_0xef8
  have hf_f04 := stage1_fetch base stage1_decode_0xf04
  have hf_f08 := stage1_fetch base stage1_decode_0xf08
  have hf_f1c := stage1_fetch base stage1_decode_0xf1c
  have hf_f20 := stage1_fetch base stage1_decode_0xf20
  have hf_f28 := stage1_fetch base stage1_decode_0xf28
  have hf_f2c := stage1_fetch base stage1_decode_0xf2c
  have hf_f40 := stage1_fetch base stage1_decode_0xf40
  have hf_f44 := stage1_fetch base stage1_decode_0xf44
  have hf_f4c := stage1_fetch base stage1_decode_0xf4c
  have hf_f50 := stage1_fetch base stage1_decode_0xf50
  have hf_f64 := stage1_fetch base stage1_decode_0xf64
  have hf_f68 := stage1_fetch base stage1_decode_0xf68
  have hf_f70 := stage1_fetch base stage1_decode_0xf70
  have hf_f74 := stage1_fetch base stage1_decode_0xf74
  have hf_f88 := stage1_fetch base stage1_decode_0xf88
  have hf_f8c := stage1_fetch base stage1_decode_0xf8c
  have hf_f94 := stage1_fetch base stage1_decode_0xf94
  have hf_f98 := stage1_fetch base stage1_decode_0xf98
  have hf_fac := stage1_fetch base stage1_decode_0xfac
  have hf_fb0 := stage1_fetch base stage1_decode_0xfb0
  have hf_fb8 := stage1_fetch base stage1_decode_0xfb8
  have hf_fbc := stage1_fetch base stage1_decode_0xfbc
  have hf_fd0 := stage1_fetch base stage1_decode_0xfd0
  have hf_fd4 := stage1_fetch base stage1_decode_0xfd4
  have hf_fdc := stage1_fetch base stage1_decode_0xfdc
  have hf_fe0 := stage1_fetch base stage1_decode_0xfe0
  have hf_ff4 := stage1_fetch base stage1_decode_0xff4
  have hf_ff8 := stage1_fetch base stage1_decode_0xff8
  have hf_1000 := stage1_fetch base stage1_decode_0x1000
  have hf_1004 := stage1_fetch base stage1_decode_0x1004
  have hf_1018 := stage1_fetch base stage1_decode_0x1018
  have hf_101c := stage1_fetch base stage1_decode_0x101c
  have hf_1020 := stage1_fetch base stage1_decode_0x1020
  wp_sym_steps 1
  refine step_mov16b (pc' := base + 0xf00#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xefc) (by wp_norm_lhs) (by pc4) ?_
  refine step_movi4s_8 (pc' := base + 0xf04#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf00) (by pc4) ?_
  -- byte 0
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xf10#64) (m := mask &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf0c)
    (by wp_norm_lhs) hm0 (byteAt mask 0).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xf14#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf10) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xf18#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf14) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xf1c#64) (written + preCnt mask 0) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf18)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 0 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem0
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xf28#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf24) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 1
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xf34#64) (m := mask >>> 8 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf30)
    (by wp_norm_lhs) hm1 (byteAt mask 1).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xf38#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf34) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xf3c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf38) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xf40#64) (written + preCnt mask 1) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf3c)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 1 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem1
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xf4c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf48) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 2
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xf58#64) (m := mask >>> 16 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf54)
    (by wp_norm_lhs) hm2 (byteAt mask 2).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xf5c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf58) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xf60#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf5c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xf64#64) (written + preCnt mask 2) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf60)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 2 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem2
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xf70#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf6c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 3
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xf7c#64) (m := mask >>> 24 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf78)
    (by wp_norm_lhs) hm3 (byteAt mask 3).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xf80#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf7c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xf84#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf80) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xf88#64) (written + preCnt mask 3) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf84)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 3 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem3
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xf94#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf90) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 4
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xfa0#64) (m := mask >>> 32 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xf9c)
    (by wp_norm_lhs) hm4 (byteAt mask 4).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xfa4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfa0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xfa8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfa4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xfac#64) (written + preCnt mask 4) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfa8)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 4 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem4
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xfb8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfb4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 5
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xfc4#64) (m := mask >>> 40 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfc0)
    (by wp_norm_lhs) hm5 (byteAt mask 5).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xfc8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfc4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xfcc#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfc8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xfd0#64) (written + preCnt mask 5) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfcc)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 5 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem5
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xfdc#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfd8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 6
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xfe8#64) (m := mask >>> 48 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfe4)
    (by wp_norm_lhs) hm6 (byteAt mask 6).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xfec#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfe8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xff0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xfec) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xff4#64) (written + preCnt mask 6) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xff0)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 6 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem6
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x1000#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xffc) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 7
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x100c#64) (m := mask >>> 56) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1008)
    (by wp_norm_lhs) hm7 (byteAt mask 7).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x1010#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x100c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x1014#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1010) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x1018#64) (written + preCnt mask 7) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1014)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 7 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem7
  wp_sym_steps 3
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ?_
  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩
  · simp only [add4s_splat32, BitVec.add_assoc]
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ (BitVec.add_zero _).symm
    exact FlatInv.init arr written
  · rw [hlen]; wp_norm_lhs
  · unfold Stage1BPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hv14]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
/-- Fast path (`base + 0xdbc#64` to `base + Stage1Labels.bs_flatten_done`):
    SWAR `MUL` prefix sums and the 4-copy LUT, correct when every byte of `mask` has at most
    4 set bits. -/
theorem bs_flatten_fast_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + 0xdbc#64)
    (hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx11 : s.readReg64 (.gpr 11#5) = popcntWord mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hv15 : s.readVReg128 15#5 = splat32 (baseIdx + 32#32))
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)
    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)
    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)
    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)
    (hx29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64)
    :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_flatten_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost Stage1BPreserved s lutBase outBase mask baseIdx written cap arr) := by
  have hle' : ∀ k, k < 8 → cntAt mask k ≤ 4 := fun k hk => hle ⟨k, hk⟩
  have hlen := bitsOfU64_length mask
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8⟩ := prefix_fields mask hle'
  have b0 : lutBase + BitVec.ofNat 64 (4096 * 0) = lutBase := BitVec.add_zero _
  have b1 : lutBase + BitVec.ofNat 64 (4096 * 1) = lutBase + 4096#64 := rfl
  have b2 : lutBase + BitVec.ofNat 64 (4096 * 2) = lutBase + 8192#64 := rfl
  have b3 : lutBase + BitVec.ofNat 64 (4096 * 3) = lutBase + 12288#64 := rfl
  have e0 : outBase + BitVec.ofNat 64 (4 * written) =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl
  have e1 := x2_step0 outBase written (preCnt mask 1)
  have e2 := x2_step0 outBase written (preCnt mask 2)
  have e3 := x2_step0 outBase written (preCnt mask 3)
  have e4 := x2_step0 outBase written (preCnt mask 4)
  have e5 := x2_step0 outBase written (preCnt mask 5)
  have e6 := x2_step0 outBase written (preCnt mask 6)
  have e7 := x2_step0 outBase written (preCnt mask 7)
  have e8 := x2_step0 outBase written (preCnt mask 8)
  have hf_dbc := stage1_fetch base stage1_decode_0xdbc
  have hf_dc0 := stage1_fetch base stage1_decode_0xdc0
  have hf_dc4 := stage1_fetch base stage1_decode_0xdc4
  have hf_dc8 := stage1_fetch base stage1_decode_0xdc8
  have hf_dcc := stage1_fetch base stage1_decode_0xdcc
  have hf_dd0 := stage1_fetch base stage1_decode_0xdd0
  have hf_dd4 := stage1_fetch base stage1_decode_0xdd4
  have hf_dd8 := stage1_fetch base stage1_decode_0xdd8
  have hf_ddc := stage1_fetch base stage1_decode_0xddc
  have hf_e20 := stage1_fetch base stage1_decode_0xe20
  have hf_e24 := stage1_fetch base stage1_decode_0xe24
  have hf_e28 := stage1_fetch base stage1_decode_0xe28
  have hf_e2c := stage1_fetch base stage1_decode_0xe2c
  have hf_e30 := stage1_fetch base stage1_decode_0xe30
  have hf_e34 := stage1_fetch base stage1_decode_0xe34
  have hf_e38 := stage1_fetch base stage1_decode_0xe38
  have hf_e3c := stage1_fetch base stage1_decode_0xe3c
  have hf_e40 := stage1_fetch base stage1_decode_0xe40
  have hf_e44 := stage1_fetch base stage1_decode_0xe44
  have hf_e48 := stage1_fetch base stage1_decode_0xe48
  have hf_e4c := stage1_fetch base stage1_decode_0xe4c
  have hf_e50 := stage1_fetch base stage1_decode_0xe50
  have hf_e54 := stage1_fetch base stage1_decode_0xe54
  have hf_e58 := stage1_fetch base stage1_decode_0xe58
  have hf_e7c := stage1_fetch base stage1_decode_0xe7c
  wp_sym_steps 9
  refine step_lut_ldr (pc' := base + 0xde4#64) (m := mask &&& 255#64) (idx := (byteAt mask 0).toNat * 4) 0
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xde0) (by rw [b0]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm0 (byteAt mask 0).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0xde8#64) (m := mask >>> 8 &&& 255#64) (idx := 1024 + (byteAt mask 1).toNat * 4) 1
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xde4) (by rw [b1]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm1 (byteAt mask 1).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0xdec#64) (m := mask >>> 16 &&& 255#64) (idx := 2048 + (byteAt mask 2).toNat * 4) 2
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xde8) (by rw [b2]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm2 (byteAt mask 2).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0xdf0#64) (m := mask >>> 24 &&& 255#64) (idx := 3072 + (byteAt mask 3).toNat * 4) 3
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xdec) (by rw [b3]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm3 (byteAt mask 3).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0xdf4#64) (m := mask >>> 32 &&& 255#64) (idx := (byteAt mask 4).toNat * 4) 0
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xdf0) (by rw [b0]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm4 (byteAt mask 4).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0xdf8#64) (m := mask >>> 40 &&& 255#64) (idx := 1024 + (byteAt mask 5).toNat * 4) 1
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xdf4) (by rw [b1]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm5 (byteAt mask 5).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0xdfc#64) (m := mask >>> 48 &&& 255#64) (idx := 2048 + (byteAt mask 6).toNat * 4) 2
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xdf8) (by rw [b2]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm6 (byteAt mask 6).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0xe00#64) (m := mask >>> 56) (idx := 3072 + (byteAt mask 7).toNat * 4) 3
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xdfc) (by rw [b3]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm7 (byteAt mask 7).isLt (by omega) (by pc4) ?_
  refine step_add4s (pc' := base + 0xe04#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe00) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xe08#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe04) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xe0c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe08) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xe10#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe0c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xe14#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe10) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xe18#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe14) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xe1c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe18) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xe20#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe1c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  wp_sym_steps 15
  refine step_out_str (pc' := base + 0xe60#64) (written + preCnt mask 0) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe5c)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 0 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem0
  refine step_out_str (pc' := base + 0xe64#64) (written + preCnt mask 1) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe60)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 1 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem1
  refine step_out_str (pc' := base + 0xe68#64) (written + preCnt mask 2) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe64)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 2 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem2
  refine step_out_str (pc' := base + 0xe6c#64) (written + preCnt mask 3) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe68)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 3 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem3
  refine step_out_str (pc' := base + 0xe70#64) (written + preCnt mask 4) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe6c)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 4 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem4
  refine step_out_str (pc' := base + 0xe74#64) (written + preCnt mask 5) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe70)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 5 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem5
  refine step_out_str (pc' := base + 0xe78#64) (written + preCnt mask 6) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe74)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 6 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem6
  refine step_out_str (pc' := base + 0xe7c#64) (written + preCnt mask 7) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xe78)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 7 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem7
  wp_sym_steps 1
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ?_
  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩
  · refine FlatInv.fast_step (c := 3) ?_ (hle' 7 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 3)
    refine FlatInv.fast_step (c := 2) ?_ (hle' 6 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 2)
    refine FlatInv.fast_step (c := 1) ?_ (hle' 5 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 1)
    refine FlatInv.fast_step (c := 0) ?_ (hle' 4 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 0)
    refine FlatInv.fast_step (c := 3) ?_ (hle' 3 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 3)
    refine FlatInv.fast_step (c := 2) ?_ (hle' 2 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 2)
    refine FlatInv.fast_step (c := 1) ?_ (hle' 1 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 1)
    refine FlatInv.fast_step (c := 0) ?_ (hle' 0 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 0)
    exact FlatInv.init arr written
  · rw [hlen]; wp_norm_lhs
  · unfold Stage1BPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx20]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx27]; wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · rw [hx29]; wp_norm_lhs
    · rw [hx30]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hv14]; wp_norm_lhs
    · rw [hv15]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
/-- Full Stage 1B flatten (`base + 0xd8c#64` to `base + Stage1Labels.bs_flatten_done`):
    9-op SWAR per-byte popcount, SWAR `≤ 4` dispatch, then the fast or dense flatten path. -/
theorem bs_flatten_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + 0xd8c#64)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hv15 : s.readVReg128 15#5 = splat32 (baseIdx + 32#32))
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)
    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)
    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)
    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)
    (hx29 : s.readReg64 (.gpr 29#5) = 0x0101010101010101#64)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x0303030303030303#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_flatten_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost Stage1BPreserved s lutBase outBase mask baseIdx written cap arr) := by
  have hf_d8c := stage1_fetch base stage1_decode_0xd8c
  have hf_d90 := stage1_fetch base stage1_decode_0xd90
  have hf_d94 := stage1_fetch base stage1_decode_0xd94
  have hf_d98 := stage1_fetch base stage1_decode_0xd98
  have hf_d9c := stage1_fetch base stage1_decode_0xd9c
  have hf_da0 := stage1_fetch base stage1_decode_0xda0
  have hf_da4 := stage1_fetch base stage1_decode_0xda4
  have hf_da8 := stage1_fetch base stage1_decode_0xda8
  have hf_dac := stage1_fetch base stage1_decode_0xdac
  have hf_db0 := stage1_fetch base stage1_decode_0xdb0
  have hf_db4 := stage1_fetch base stage1_decode_0xdb4
  have hf_db8 := stage1_fetch base stage1_decode_0xdb8
  wp_sym_steps 9
  rw [swar_popcnt_eq_popcntWord]
  wp_sym_steps 3
  have hsw := swar_le4_check_iff (cnt8 (getByte8 mask 0)) (cnt8 (getByte8 mask 1))
    (cnt8 (getByte8 mask 2)) (cnt8 (getByte8 mask 3)) (cnt8 (getByte8 mask 4))
    (cnt8 (getByte8 mask 5)) (cnt8 (getByte8 mask 6)) (cnt8 (getByte8 mask 7))
    (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _)
  refine SepWP.ite (State.pc_setPC _ _) (fun _ => ?_) (fun hc => ?_)
  · refine SepWP.mono (bs_flatten_dense_spec base lutBase outBase mask baseIdx written cap arr _
      (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) hcap (by wp_norm_lhs) (by wp_norm_lhs)) ?_
    intro sf Pf _ _ hp
    refine FlattenPost.rebase (pres := Stage1BPreserved) (fun h1 h2 => h1.trans h2) ?_ hp
    unfold Stage1BPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx20]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx25]; wp_norm_lhs
    · wp_norm_lhs
    · rw [hx27]; wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · rw [hx29]; wp_norm_lhs
    · rw [hx30]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hv14]; wp_norm_lhs
    · rw [hv15]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
  · have hz := hsw.symm.trans (Decidable.not_not.mp hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hz
    have hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4 := by
      intro k
      match k with
      | ⟨0, _⟩ => exact le4_of_cnt8 _ h0
      | ⟨1, _⟩ => exact le4_of_cnt8 _ h1
      | ⟨2, _⟩ => exact le4_of_cnt8 _ h2
      | ⟨3, _⟩ => exact le4_of_cnt8 _ h3
      | ⟨4, _⟩ => exact le4_of_cnt8 _ h4
      | ⟨5, _⟩ => exact le4_of_cnt8 _ h5
      | ⟨6, _⟩ => exact le4_of_cnt8 _ h6
      | ⟨7, _⟩ => exact le4_of_cnt8 _ h7
      | ⟨n + 8, h⟩ => omega
    refine SepWP.mono (bs_flatten_fast_spec base lutBase outBase mask baseIdx written cap arr _
      (by wp_norm_lhs) (by wp_norm_lhs) hle (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) hcap (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)) ?_
    intro sf Pf _ _ hp
    refine FlattenPost.rebase (pres := Stage1BPreserved) (fun h1 h2 => h1.trans h2) ?_ hp
    unfold Stage1BPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx20]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx25]; wp_norm_lhs
    · wp_norm_lhs
    · rw [hx27]; wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · rw [hx29]; wp_norm_lhs
    · rw [hx30]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hv14]; wp_norm_lhs
    · rw [hv15]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
/-- Dense path (`base + Stage1Labels.utf8_flatten_dense` to `base + Stage1Labels.utf8_nobs_done`):
    the interleaved 8 KB LUT, correct for every `mask`. -/
theorem utf8_flatten_dense_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + Stage1Labels.utf8_flatten_dense)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx11 : s.readReg64 (.gpr 11#5) = popcntWord mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.utf8_nobs_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost Utf8FlattenPreserved s lutBase outBase mask baseIdx written cap arr) := by
  have hlen := bitsOfU64_length mask
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := popcnt_fields mask
  have e0 : outBase + BitVec.ofNat 64 (4 * written) =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl
  have e1 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) +
      BitVec.ofNat 64 (cntAt mask 0) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 1)) :=
    x2_step outBase written (preCnt mask 0) (cntAt mask 0) _ rfl
  have e2 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 1)) +
      BitVec.ofNat 64 (cntAt mask 1) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 2)) :=
    x2_step outBase written (preCnt mask 1) (cntAt mask 1) _ rfl
  have e3 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 2)) +
      BitVec.ofNat 64 (cntAt mask 2) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 3)) :=
    x2_step outBase written (preCnt mask 2) (cntAt mask 2) _ rfl
  have e4 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 3)) +
      BitVec.ofNat 64 (cntAt mask 3) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 4)) :=
    x2_step outBase written (preCnt mask 3) (cntAt mask 3) _ rfl
  have e5 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 4)) +
      BitVec.ofNat 64 (cntAt mask 4) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 5)) :=
    x2_step outBase written (preCnt mask 4) (cntAt mask 4) _ rfl
  have e6 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 5)) +
      BitVec.ofNat 64 (cntAt mask 5) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 6)) :=
    x2_step outBase written (preCnt mask 5) (cntAt mask 5) _ rfl
  have e7 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 6)) +
      BitVec.ofNat 64 (cntAt mask 6) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 7)) :=
    x2_step outBase written (preCnt mask 6) (cntAt mask 6) _ rfl
  have e8 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 7)) +
      BitVec.ofNat 64 (cntAt mask 7) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 8)) :=
    x2_step outBase written (preCnt mask 7) (cntAt mask 7) _ rfl
  have hf_a4c := stage1_fetch base stage1_decode_0xa4c
  have hf_a58 := stage1_fetch base stage1_decode_0xa58
  have hf_a5c := stage1_fetch base stage1_decode_0xa5c
  have hf_a70 := stage1_fetch base stage1_decode_0xa70
  have hf_a74 := stage1_fetch base stage1_decode_0xa74
  have hf_a7c := stage1_fetch base stage1_decode_0xa7c
  have hf_a80 := stage1_fetch base stage1_decode_0xa80
  have hf_a94 := stage1_fetch base stage1_decode_0xa94
  have hf_a98 := stage1_fetch base stage1_decode_0xa98
  have hf_aa0 := stage1_fetch base stage1_decode_0xaa0
  have hf_aa4 := stage1_fetch base stage1_decode_0xaa4
  have hf_ab8 := stage1_fetch base stage1_decode_0xab8
  have hf_abc := stage1_fetch base stage1_decode_0xabc
  have hf_ac4 := stage1_fetch base stage1_decode_0xac4
  have hf_ac8 := stage1_fetch base stage1_decode_0xac8
  have hf_adc := stage1_fetch base stage1_decode_0xadc
  have hf_ae0 := stage1_fetch base stage1_decode_0xae0
  have hf_ae8 := stage1_fetch base stage1_decode_0xae8
  have hf_aec := stage1_fetch base stage1_decode_0xaec
  have hf_b00 := stage1_fetch base stage1_decode_0xb00
  have hf_b04 := stage1_fetch base stage1_decode_0xb04
  have hf_b0c := stage1_fetch base stage1_decode_0xb0c
  have hf_b10 := stage1_fetch base stage1_decode_0xb10
  have hf_b24 := stage1_fetch base stage1_decode_0xb24
  have hf_b28 := stage1_fetch base stage1_decode_0xb28
  have hf_b30 := stage1_fetch base stage1_decode_0xb30
  have hf_b34 := stage1_fetch base stage1_decode_0xb34
  have hf_b48 := stage1_fetch base stage1_decode_0xb48
  have hf_b4c := stage1_fetch base stage1_decode_0xb4c
  have hf_b54 := stage1_fetch base stage1_decode_0xb54
  have hf_b58 := stage1_fetch base stage1_decode_0xb58
  have hf_b6c := stage1_fetch base stage1_decode_0xb6c
  have hf_b70 := stage1_fetch base stage1_decode_0xb70
  have hf_b74 := stage1_fetch base stage1_decode_0xb74
  wp_sym_steps 1
  refine step_mov16b (pc' := base + 0xa54#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa50) (by wp_norm_lhs) (by pc4) ?_
  refine step_movi4s_8 (pc' := base + 0xa58#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa54) (by pc4) ?_
  -- byte 0
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xa64#64) (m := mask &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa60)
    (by wp_norm_lhs) hm0 (byteAt mask 0).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xa68#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa64) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xa6c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa68) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xa70#64) (written + preCnt mask 0) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa6c)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 0 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem0
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xa7c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa78) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 1
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xa88#64) (m := mask >>> 8 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa84)
    (by wp_norm_lhs) hm1 (byteAt mask 1).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xa8c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa88) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xa90#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa8c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xa94#64) (written + preCnt mask 1) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa90)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 1 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem1
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xaa0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa9c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 2
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xaac#64) (m := mask >>> 16 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xaa8)
    (by wp_norm_lhs) hm2 (byteAt mask 2).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xab0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xaac) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xab4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xab0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xab8#64) (written + preCnt mask 2) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xab4)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 2 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem2
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xac4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xac0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 3
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xad0#64) (m := mask >>> 24 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xacc)
    (by wp_norm_lhs) hm3 (byteAt mask 3).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xad4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xad0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xad8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xad4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xadc#64) (written + preCnt mask 3) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xad8)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 3 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem3
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xae8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xae4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 4
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xaf4#64) (m := mask >>> 32 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xaf0)
    (by wp_norm_lhs) hm4 (byteAt mask 4).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xaf8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xaf4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xafc#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xaf8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xb00#64) (written + preCnt mask 4) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xafc)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 4 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem4
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xb0c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb08) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 5
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xb18#64) (m := mask >>> 40 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb14)
    (by wp_norm_lhs) hm5 (byteAt mask 5).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xb1c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb18) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xb20#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb1c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xb24#64) (written + preCnt mask 5) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb20)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 5 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem5
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xb30#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb2c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 6
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xb3c#64) (m := mask >>> 48 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb38)
    (by wp_norm_lhs) hm6 (byteAt mask 6).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xb40#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb3c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xb44#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb40) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xb48#64) (written + preCnt mask 6) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb44)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 6 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem6
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0xb54#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb50) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 7
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0xb60#64) (m := mask >>> 56) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb5c)
    (by wp_norm_lhs) hm7 (byteAt mask 7).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0xb64#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb60) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0xb68#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb64) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0xb6c#64) (written + preCnt mask 7) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xb68)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 7 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem7
  wp_sym_steps 3
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ?_
  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩
  · simp only [add4s_splat32, BitVec.add_assoc]
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ (BitVec.add_zero _).symm
    exact FlatInv.init arr written
  · rw [hlen]; wp_norm_lhs
  · unfold Utf8FlattenPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
/-- Fast path (`base + 0x98c#64` to `base + Stage1Labels.utf8_nobs_done`):
    SWAR `MUL` prefix sums and the 4-copy LUT, correct when every byte of `mask` has at most
    4 set bits. -/
theorem utf8_flatten_fast_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + 0x98c#64)
    (hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx17 : s.readReg64 (.gpr 17#5) = popcntWord mask * 0x0101010101010101#64)
    (hx15 : s.readReg64 (.gpr 15#5) = (popcntWord mask * 0x0101010101010101#64) >>> 56)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hv15 : s.readVReg128 15#5 = splat32 (baseIdx + 32#32))
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)
    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)
    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)
    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)
    :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.utf8_nobs_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost Utf8FlattenPreserved s lutBase outBase mask baseIdx written cap arr) := by
  have hle' : ∀ k, k < 8 → cntAt mask k ≤ 4 := fun k hk => hle ⟨k, hk⟩
  have hlen := bitsOfU64_length mask
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask
  obtain ⟨hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8⟩ := prefix_fields mask hle'
  have b0 : lutBase + BitVec.ofNat 64 (4096 * 0) = lutBase := BitVec.add_zero _
  have b1 : lutBase + BitVec.ofNat 64 (4096 * 1) = lutBase + 4096#64 := rfl
  have b2 : lutBase + BitVec.ofNat 64 (4096 * 2) = lutBase + 8192#64 := rfl
  have b3 : lutBase + BitVec.ofNat 64 (4096 * 3) = lutBase + 12288#64 := rfl
  have e0 : outBase + BitVec.ofNat 64 (4 * written) =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl
  have e1 := x2_step0 outBase written (preCnt mask 1)
  have e2 := x2_step0 outBase written (preCnt mask 2)
  have e3 := x2_step0 outBase written (preCnt mask 3)
  have e4 := x2_step0 outBase written (preCnt mask 4)
  have e5 := x2_step0 outBase written (preCnt mask 5)
  have e6 := x2_step0 outBase written (preCnt mask 6)
  have e7 := x2_step0 outBase written (preCnt mask 7)
  have e8 := x2_step0 outBase written (preCnt mask 8)
  have hf_98c := stage1_fetch base stage1_decode_0x98c
  have hf_990 := stage1_fetch base stage1_decode_0x990
  have hf_994 := stage1_fetch base stage1_decode_0x994
  have hf_998 := stage1_fetch base stage1_decode_0x998
  have hf_99c := stage1_fetch base stage1_decode_0x99c
  have hf_9a0 := stage1_fetch base stage1_decode_0x9a0
  have hf_9a4 := stage1_fetch base stage1_decode_0x9a4
  have hf_9a8 := stage1_fetch base stage1_decode_0x9a8
  have hf_9ec := stage1_fetch base stage1_decode_0x9ec
  have hf_9f0 := stage1_fetch base stage1_decode_0x9f0
  have hf_9f4 := stage1_fetch base stage1_decode_0x9f4
  have hf_9f8 := stage1_fetch base stage1_decode_0x9f8
  have hf_9fc := stage1_fetch base stage1_decode_0x9fc
  have hf_a00 := stage1_fetch base stage1_decode_0xa00
  have hf_a04 := stage1_fetch base stage1_decode_0xa04
  have hf_a08 := stage1_fetch base stage1_decode_0xa08
  have hf_a0c := stage1_fetch base stage1_decode_0xa0c
  have hf_a10 := stage1_fetch base stage1_decode_0xa10
  have hf_a14 := stage1_fetch base stage1_decode_0xa14
  have hf_a18 := stage1_fetch base stage1_decode_0xa18
  have hf_a1c := stage1_fetch base stage1_decode_0xa1c
  have hf_a20 := stage1_fetch base stage1_decode_0xa20
  have hf_a44 := stage1_fetch base stage1_decode_0xa44
  have hf_a48 := stage1_fetch base stage1_decode_0xa48
  wp_sym_steps 8
  refine step_lut_ldr (pc' := base + 0x9b0#64) (m := mask &&& 255#64) (idx := (byteAt mask 0).toNat * 4) 0
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9ac) (by rw [b0]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm0 (byteAt mask 0).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x9b4#64) (m := mask >>> 8 &&& 255#64) (idx := 1024 + (byteAt mask 1).toNat * 4) 1
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9b0) (by rw [b1]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm1 (byteAt mask 1).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x9b8#64) (m := mask >>> 16 &&& 255#64) (idx := 2048 + (byteAt mask 2).toNat * 4) 2
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9b4) (by rw [b2]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm2 (byteAt mask 2).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x9bc#64) (m := mask >>> 24 &&& 255#64) (idx := 3072 + (byteAt mask 3).toNat * 4) 3
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9b8) (by rw [b3]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm3 (byteAt mask 3).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x9c0#64) (m := mask >>> 32 &&& 255#64) (idx := (byteAt mask 4).toNat * 4) 0
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9bc) (by rw [b0]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm4 (byteAt mask 4).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x9c4#64) (m := mask >>> 40 &&& 255#64) (idx := 1024 + (byteAt mask 5).toNat * 4) 1
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9c0) (by rw [b1]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm5 (byteAt mask 5).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x9c8#64) (m := mask >>> 48 &&& 255#64) (idx := 2048 + (byteAt mask 6).toNat * 4) 2
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9c4) (by rw [b2]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm6 (byteAt mask 6).isLt (by omega) (by pc4) ?_
  refine step_lut_ldr (pc' := base + 0x9cc#64) (m := mask >>> 56) (idx := 3072 + (byteAt mask 7).toNat * 4) 3
    (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9c8) (by rw [b3]; wp_norm_lhs) (by wp_norm_lhs) (by omega) hm7 (byteAt mask 7).isLt (by omega) (by pc4) ?_
  refine step_add4s (pc' := base + 0x9d0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9cc) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x9d4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9d0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x9d8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9d4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x9dc#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9d8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x9e0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9dc) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x9e4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9e0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x9e8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9e4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x9ec#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x9e8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  wp_sym_steps 14
  refine step_out_str (pc' := base + 0xa28#64) (written + preCnt mask 0) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa24)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 0 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem0
  refine step_out_str (pc' := base + 0xa2c#64) (written + preCnt mask 1) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa28)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 1 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem1
  refine step_out_str (pc' := base + 0xa30#64) (written + preCnt mask 2) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa2c)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 2 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem2
  refine step_out_str (pc' := base + 0xa34#64) (written + preCnt mask 3) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa30)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 3 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem3
  refine step_out_str (pc' := base + 0xa38#64) (written + preCnt mask 4) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa34)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 4 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem4
  refine step_out_str (pc' := base + 0xa3c#64) (written + preCnt mask 5) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa38)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 5 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem5
  refine step_out_str (pc' := base + 0xa40#64) (written + preCnt mask 6) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa3c)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 6 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem6
  refine step_out_str (pc' := base + 0xa44#64) (written + preCnt mask 7) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0xa40)
    (by wp_norm_lhs) (by wp_norm_lhs) (by have := preCnt_mono mask (show 7 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem7
  wp_sym_steps 2
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ?_
  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩
  · refine FlatInv.fast_step (c := 3) ?_ (hle' 7 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 3)
    refine FlatInv.fast_step (c := 2) ?_ (hle' 6 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 2)
    refine FlatInv.fast_step (c := 1) ?_ (hle' 5 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 1)
    refine FlatInv.fast_step (c := 0) ?_ (hle' 4 (by omega)) (by omega) (by omega) (bv32_fast_hi baseIdx 0)
    refine FlatInv.fast_step (c := 3) ?_ (hle' 3 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 3)
    refine FlatInv.fast_step (c := 2) ?_ (hle' 2 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 2)
    refine FlatInv.fast_step (c := 1) ?_ (hle' 1 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 1)
    refine FlatInv.fast_step (c := 0) ?_ (hle' 0 (by omega)) (by omega) (by omega) (bv32_fast_lo baseIdx 0)
    exact FlatInv.init arr written
  · rw [hlen]; wp_norm_lhs
  · unfold Utf8FlattenPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx20]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx27]; wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · wp_norm_lhs
    · rw [hx30]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
/-- UTF-8 `> 8` structural-indices flatten (`base + Stage1Labels.utf8_flatten_gt8` to `base + Stage1Labels.utf8_nobs_done`):
    materializes `v14`/`v15` from `w26`, tests `≤ 4` per byte using precomputed
    `x11`/`x17`/`x15`, and dispatches to the fast or dense flatten path. -/
theorem utf8_flatten_gt8_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + Stage1Labels.utf8_flatten_gt8)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx11 : s.readReg64 (.gpr 11#5) = swarBytePopcnt mask)
    (hx17 : s.readReg64 (.gpr 17#5) = swarBytePopcnt mask * 0x0101010101010101#64)
    (hx15 : s.readReg64 (.gpr 15#5) = (swarBytePopcnt mask * 0x0101010101010101#64) >>> 56)
    (hx26 : (s.readReg64 (.gpr 26#5)).truncate 32 = baseIdx)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase)
    (hx27 : s.readReg64 (.gpr 27#5) = lutBase + 4096#64)
    (hx30 : s.readReg64 (.gpr 30#5) = lutBase + 8192#64)
    (hx20 : s.readReg64 (.gpr 20#5) = lutBase + 12288#64)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x0303030303030303#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.utf8_nobs_done) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost Utf8FlattenPreserved s lutBase outBase mask baseIdx written cap arr) := by
  rw [swarBytePopcnt_eq_popcntWord] at hx11 hx17 hx15
  have hf_978 := stage1_fetch base stage1_decode_0x978
  have hf_980 := stage1_fetch base stage1_decode_0x980
  have hf_984 := stage1_fetch base stage1_decode_0x984
  have hf_988 := stage1_fetch base stage1_decode_0x988
  refine step_dup4s_val (pc' := base + 0x978#64) (r := .gpr 26#5) (v := baseIdx) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x974) rfl (by wp_norm_lhs) (by pc4) ?_
  wp_sym_steps 1
  refine step_dup4s_val (pc' := base + 0x980#64) (r := .gpr 12#5) (v := baseIdx + 32#32) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x97c) rfl (by wp_norm_lhs) (by pc4) ?_
  wp_sym_steps 3
  have hsw := swar_le4_check_iff (cnt8 (getByte8 mask 0)) (cnt8 (getByte8 mask 1))
    (cnt8 (getByte8 mask 2)) (cnt8 (getByte8 mask 3)) (cnt8 (getByte8 mask 4))
    (cnt8 (getByte8 mask 5)) (cnt8 (getByte8 mask 6)) (cnt8 (getByte8 mask 7))
    (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _) (cnt8_le8 _)
  refine SepWP.ite (State.pc_setPC _ _) (fun _ => ?_) (fun hc => ?_)
  · refine SepWP.mono (utf8_flatten_dense_spec base lutBase outBase mask baseIdx written cap arr _
      (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) hcap (by wp_norm_lhs) (by wp_norm_lhs)) ?_
    intro sf Pf _ _ hp
    refine FlattenPost.rebase (pres := Utf8FlattenPreserved) (fun h1 h2 => h1.trans h2) ?_ hp
    unfold Utf8FlattenPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx20]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx25]; wp_norm_lhs
    · wp_norm_lhs
    · rw [hx27]; wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · wp_norm_lhs
    · rw [hx30]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
  · have hz := hsw.symm.trans (Decidable.not_not.mp hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hz
    have hle : ∀ k : Fin 8, bytePopcnt (getByte8 mask k) ≤ 4 := by
      intro k
      match k with
      | ⟨0, _⟩ => exact le4_of_cnt8 _ h0
      | ⟨1, _⟩ => exact le4_of_cnt8 _ h1
      | ⟨2, _⟩ => exact le4_of_cnt8 _ h2
      | ⟨3, _⟩ => exact le4_of_cnt8 _ h3
      | ⟨4, _⟩ => exact le4_of_cnt8 _ h4
      | ⟨5, _⟩ => exact le4_of_cnt8 _ h5
      | ⟨6, _⟩ => exact le4_of_cnt8 _ h6
      | ⟨7, _⟩ => exact le4_of_cnt8 _ h7
      | ⟨n + 8, h⟩ => omega
    refine SepWP.mono (utf8_flatten_fast_spec base lutBase outBase mask baseIdx written cap arr _
      (by wp_norm_lhs) (by wp_norm_lhs) hle (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) hcap (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)) ?_
    intro sf Pf _ _ hp
    refine FlattenPost.rebase (pres := Utf8FlattenPreserved) (fun h1 h2 => h1.trans h2) ?_ hp
    unfold Utf8FlattenPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx20]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx25]; wp_norm_lhs
    · wp_norm_lhs
    · rw [hx27]; wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · wp_norm_lhs
    · rw [hx30]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
/-- Drain-loop dense flatten (`base + 0x1184#64` to `base + 0x12b8#64`):
    `cnt.8b` per-byte popcount followed by the interleaved 8 KB dense LUT. -/
theorem drain_dense_spec (base lutBase outBase mask : BitVec 64)
    (baseIdx : BitVec 32) (written cap : Nat) (arr : Nat → BitVec 32) (s : State)
    (hrun : s.status = .Running) (hpc : s.pc = base + 0x1184#64)
    (hx10 : s.readReg64 (.gpr 10#5) = mask)
    (hx2 : s.readReg64 (.gpr 2#5) = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 mask).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hx28 : s.readReg64 (.gpr 28#5) = lutBase) :
    SepWP (stage1WordsProgram base) (base + 0x12b8#64) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr)
      (FlattenPost DrainPreserved s lutBase outBase mask baseIdx written cap arr) := by
  have hlen := bitsOfU64_length mask
  obtain ⟨hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩ := mask_fields mask
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := popcnt_fields mask
  have e0 : outBase + BitVec.ofNat 64 (4 * written) =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) := rfl
  have e1 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 0)) +
      BitVec.ofNat 64 (cntAt mask 0) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 1)) :=
    x2_step outBase written (preCnt mask 0) (cntAt mask 0) _ rfl
  have e2 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 1)) +
      BitVec.ofNat 64 (cntAt mask 1) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 2)) :=
    x2_step outBase written (preCnt mask 1) (cntAt mask 1) _ rfl
  have e3 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 2)) +
      BitVec.ofNat 64 (cntAt mask 2) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 3)) :=
    x2_step outBase written (preCnt mask 2) (cntAt mask 2) _ rfl
  have e4 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 3)) +
      BitVec.ofNat 64 (cntAt mask 3) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 4)) :=
    x2_step outBase written (preCnt mask 3) (cntAt mask 3) _ rfl
  have e5 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 4)) +
      BitVec.ofNat 64 (cntAt mask 4) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 5)) :=
    x2_step outBase written (preCnt mask 4) (cntAt mask 4) _ rfl
  have e6 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 5)) +
      BitVec.ofNat 64 (cntAt mask 5) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 6)) :=
    x2_step outBase written (preCnt mask 5) (cntAt mask 5) _ rfl
  have e7 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 6)) +
      BitVec.ofNat 64 (cntAt mask 6) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 7)) :=
    x2_step outBase written (preCnt mask 6) (cntAt mask 6) _ rfl
  have e8 : outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 7)) +
      BitVec.ofNat 64 (cntAt mask 7) <<< 2 =
      outBase + BitVec.ofNat 64 (4 * (written + preCnt mask 8)) :=
    x2_step outBase written (preCnt mask 7) (cntAt mask 7) _ rfl
  have hf_1190 := stage1_fetch base stage1_decode_0x1190
  have hf_119c := stage1_fetch base stage1_decode_0x119c
  have hf_11a0 := stage1_fetch base stage1_decode_0x11a0
  have hf_11b4 := stage1_fetch base stage1_decode_0x11b4
  have hf_11b8 := stage1_fetch base stage1_decode_0x11b8
  have hf_11c0 := stage1_fetch base stage1_decode_0x11c0
  have hf_11c4 := stage1_fetch base stage1_decode_0x11c4
  have hf_11d8 := stage1_fetch base stage1_decode_0x11d8
  have hf_11dc := stage1_fetch base stage1_decode_0x11dc
  have hf_11e4 := stage1_fetch base stage1_decode_0x11e4
  have hf_11e8 := stage1_fetch base stage1_decode_0x11e8
  have hf_11fc := stage1_fetch base stage1_decode_0x11fc
  have hf_1200 := stage1_fetch base stage1_decode_0x1200
  have hf_1208 := stage1_fetch base stage1_decode_0x1208
  have hf_120c := stage1_fetch base stage1_decode_0x120c
  have hf_1220 := stage1_fetch base stage1_decode_0x1220
  have hf_1224 := stage1_fetch base stage1_decode_0x1224
  have hf_122c := stage1_fetch base stage1_decode_0x122c
  have hf_1230 := stage1_fetch base stage1_decode_0x1230
  have hf_1244 := stage1_fetch base stage1_decode_0x1244
  have hf_1248 := stage1_fetch base stage1_decode_0x1248
  have hf_1250 := stage1_fetch base stage1_decode_0x1250
  have hf_1254 := stage1_fetch base stage1_decode_0x1254
  have hf_1268 := stage1_fetch base stage1_decode_0x1268
  have hf_126c := stage1_fetch base stage1_decode_0x126c
  have hf_1274 := stage1_fetch base stage1_decode_0x1274
  have hf_1278 := stage1_fetch base stage1_decode_0x1278
  have hf_128c := stage1_fetch base stage1_decode_0x128c
  have hf_1290 := stage1_fetch base stage1_decode_0x1290
  have hf_1298 := stage1_fetch base stage1_decode_0x1298
  have hf_129c := stage1_fetch base stage1_decode_0x129c
  have hf_12b0 := stage1_fetch base stage1_decode_0x12b0
  have hf_12b4 := stage1_fetch base stage1_decode_0x12b4
  refine step_fmov_d_x (pc' := base + 0x1188#64) (r := .gpr 10#5) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1184) rfl (by wp_norm_lhs) (by pc4) ?_
  refine step_cnt8b (pc' := base + 0x118c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1188) (by wp_norm_lhs) (by pc4) ?_
  refine step_fmov_x_d (pc' := base + 0x1190#64) (r := .gpr 11#5) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x118c) rfl (by wp_norm_lhs) (by pc4) ?_
  simp only [trunc64_zext128]
  wp_sym_steps 1
  refine step_mov16b (pc' := base + 0x1198#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1194) (by wp_norm_lhs) (by pc4) ?_
  refine step_movi4s_8 (pc' := base + 0x119c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1198) (by pc4) ?_
  -- byte 0
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x11a8#64) (m := mask &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11a4)
    (by wp_norm_lhs) hm0 (byteAt mask 0).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x11ac#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11a8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x11b0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11ac) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x11b4#64) (written + preCnt mask 0) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11b0)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 0 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem0
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x11c0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11bc) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 1
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x11cc#64) (m := mask >>> 8 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11c8)
    (by wp_norm_lhs) hm1 (byteAt mask 1).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x11d0#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11cc) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x11d4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11d0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x11d8#64) (written + preCnt mask 1) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11d4)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 1 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem1
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x11e4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11e0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 2
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x11f0#64) (m := mask >>> 16 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11ec)
    (by wp_norm_lhs) hm2 (byteAt mask 2).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x11f4#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11f0) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x11f8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11f4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x11fc#64) (written + preCnt mask 2) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x11f8)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 2 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem2
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x1208#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1204) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 3
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x1214#64) (m := mask >>> 24 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1210)
    (by wp_norm_lhs) hm3 (byteAt mask 3).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x1218#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1214) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x121c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1218) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x1220#64) (written + preCnt mask 3) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x121c)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 3 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem3
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x122c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1228) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 4
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x1238#64) (m := mask >>> 32 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1234)
    (by wp_norm_lhs) hm4 (byteAt mask 4).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x123c#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1238) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x1240#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x123c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x1244#64) (written + preCnt mask 4) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1240)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 4 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem4
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x1250#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x124c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 5
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x125c#64) (m := mask >>> 40 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1258)
    (by wp_norm_lhs) hm5 (byteAt mask 5).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x1260#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x125c) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x1264#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1260) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x1268#64) (written + preCnt mask 5) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1264)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 5 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem5
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x1274#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1270) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 6
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x1280#64) (m := mask >>> 48 &&& 255#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x127c)
    (by wp_norm_lhs) hm6 (byteAt mask 6).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x1284#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1280) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x1288#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1284) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x128c#64) (written + preCnt mask 6) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1288)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 6 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem6
  wp_sym_steps 2
  refine step_add4s (pc' := base + 0x1298#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x1294) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  -- byte 7
  wp_sym_steps 2
  refine step_lut_ldp (pc' := base + 0x12a4#64) (m := mask >>> 56) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x12a0)
    (by wp_norm_lhs) hm7 (byteAt mask 7).isLt (by pc4) ?_
  refine step_add4s (pc' := base + 0x12a8#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x12a4) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_add4s (pc' := base + 0x12ac#64) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x12a8) (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine step_out_stp (pc' := base + 0x12b0#64) (written + preCnt mask 7) (by wp_norm_lhs) (by wp_norm_lhs) (stage1_fetch base stage1_decode_0x12ac)
    (by wp_norm_lhs) (by wp_norm_lhs) (by wp_norm_lhs)
    (by have := preCnt_mono mask (show 7 ≤ 8 by omega); omega) (by pc4) ?_
  intro mem7
  wp_sym_steps 2
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ?_
  refine ⟨_, rfl, and4_of (FlatInv.final ?_) ?_ ?_⟩
  · simp only [add4s_splat32, BitVec.add_assoc]
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ rfl
    refine FlatInv.dense_step ?_ (BitVec.add_zero _).symm
    exact FlatInv.init arr written
  · rw [hlen]; wp_norm_lhs
  · unfold DrainPreserved
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hx28]; wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · wp_norm_lhs
    · rw [hv14]; wp_norm_lhs
    · wp_norm_lhs

/- END GENERATED FLATTEN SPECS -/

end SimdJson.Proofs.FlattenAsm
