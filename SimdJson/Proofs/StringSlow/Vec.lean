import SimdJson.Proofs.StringSlow.Decodes

/-!
# `.Lstring_slow`: vector facts

`umin.16b` (the running minimum of copied bytes), and the 16 bytes a `q` register loaded from a
byte list holds.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.NeonSteps (lane8 pack16 lane8_pack16 zipSimdLanes_16b)

/-- `umin.16b vd, vn, vm`. -/
def umin16 (vn vm : BitVec 128) : BitVec 128 :=
  zipSimdLanes true 8 vn vm (fun a b => intToSimdLane 8 (min (simdLaneUInt 8 a) (simdLaneUInt 8 b)))

theorem exec_umin16 (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 rm 0b01101#5 rn rd) s =
      (s.writeVReg128 rd (umin16 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem step_umin16 {prog : Program} {target_pc : BitVec 64}
    {s s' : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rm rn rd : BitVec 5}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdThreeSame true true 0#2 rm 0b01101#5 rn rd))
    (hexec : (s.writeVReg128 rd (umin16 (s.readVReg128 rn) (s.readVReg128 rm))).setPC (pc + 4#64) = s')
    (hnext : SepWP prog target_pc s' P post oom) :
    SepWP prog target_pc s P post oom :=
  SimdJson.Proofs.NeonSteps.step_neon_vreg hpc hrun hfetch (fun svc => exec_umin16 svc rm rn rd s)
    hexec hnext

theorem intToSimdLane_min8 (x y : BitVec 128) :
    intToSimdLane 8 (min (simdLaneUInt 8 x) (simdLaneUInt 8 y)) =
      if (x &&& 255#128).ule (y &&& 255#128) then x &&& 255#128 else y &&& 255#128 := by
  have hm : (1#128 <<< 8) - 1#128 = 255#128 := by decide
  have hofi : ∀ z : BitVec 128, BitVec.ofInt 128 (Int.ofNat z.toNat) = z := fun z => by
    rw [show Int.ofNat z.toNat = (z.toNat : Int) from rfl, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  simp only [intToSimdLane, simdLaneUInt, hm, Int.min_def]
  by_cases h : (x &&& 255#128).toNat ≤ (y &&& 255#128).toNat
  · have hu : (x &&& 255#128).ule (y &&& 255#128) = true := by
      simp only [BitVec.ule, decide_eq_true_eq]; exact h
    rw [hu, if_pos rfl]
    split
    · rw [hofi]; bv_decide
    · rename_i h'; exact absurd (Int.ofNat_le.mpr h) h'
  · have hu : (x &&& 255#128).ule (y &&& 255#128) = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not]; exact h
    rw [hu]
    simp only [Bool.false_eq_true, if_false]
    split
    · rename_i h'; exact absurd (Int.ofNat_le.mp h') h
    · rw [hofi]; bv_decide

theorem min_lane_aux (x y : BitVec 128) :
    BitVec.truncate 8
      ((if (x &&& 1#128 <<< 8 - 1#128 &&& 255#128).ule (y &&& 1#128 <<< 8 - 1#128 &&& 255#128) = true
        then x &&& 1#128 <<< 8 - 1#128 &&& 255#128
        else y &&& 1#128 <<< 8 - 1#128 &&& 255#128) &&& 1#128 <<< 8 - 1#128) =
      if BitVec.truncate 8 x ≤ BitVec.truncate 8 y then BitVec.truncate 8 x
      else BitVec.truncate 8 y := by
  bv_decide

theorem lane8_umin16 (a b : BitVec 128) (i : Fin 16) :
    lane8 (umin16 a b) i = if lane8 a i ≤ lane8 b i then lane8 a i else lane8 b i := by
  rw [umin16, zipSimdLanes_16b, lane8_pack16]
  · simp only [intToSimdLane_min8]
    simp only [lane8]
    exact min_lane_aux _ _
  · intro k _
    bv_decide

/-- Some lane of `v` is below `0x20` (the form of `Inv.v25`). -/
def Low (v : BitVec 128) : Prop := ∃ i : Fin 16, (lane8 v i).toNat < 0x20

theorem low_umin16 (a b : BitVec 128) : Low (umin16 a b) ↔ Low a ∨ Low b := by
  unfold Low
  simp only [lane8_umin16]
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : lane8 a i ≤ lane8 b i
    · rw [if_pos h] at hi; exact Or.inl ⟨i, hi⟩
    · rw [if_neg h] at hi; exact Or.inr ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · refine ⟨i, ?_⟩
      split
      · exact hi
      · rename_i h; rw [BitVec.le_def] at h; omega
    · refine ⟨i, ?_⟩
      split
      · rename_i h; rw [BitVec.le_def] at h; omega
      · exact hi

/-- The 16 bytes of `bs` from `off`, as a `q` register loaded by `ldr`/`ldp` (two `pack64`s). -/
def vec16 (bs : List (BitVec 8)) (off : Nat) : BitVec 128 :=
  pack64 (bs.getD (off + 8) 0#8) (bs.getD (off + 8 + 1) 0#8) (bs.getD (off + 8 + 2) 0#8)
    (bs.getD (off + 8 + 3) 0#8) (bs.getD (off + 8 + 4) 0#8) (bs.getD (off + 8 + 5) 0#8)
    (bs.getD (off + 8 + 6) 0#8) (bs.getD (off + 8 + 7) 0#8) ++
  pack64 (bs.getD off 0#8) (bs.getD (off + 1) 0#8) (bs.getD (off + 2) 0#8)
    (bs.getD (off + 3) 0#8) (bs.getD (off + 4) 0#8) (bs.getD (off + 5) 0#8)
    (bs.getD (off + 6) 0#8) (bs.getD (off + 7) 0#8)

theorem lanes_pack (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    let v := pack64 b8 b9 b10 b11 b12 b13 b14 b15 ++ pack64 b0 b1 b2 b3 b4 b5 b6 b7
    (v >>> 0).truncate 8 = b0 ∧ (v >>> 8).truncate 8 = b1 ∧ (v >>> 16).truncate 8 = b2 ∧
    (v >>> 24).truncate 8 = b3 ∧ (v >>> 32).truncate 8 = b4 ∧ (v >>> 40).truncate 8 = b5 ∧
    (v >>> 48).truncate 8 = b6 ∧ (v >>> 56).truncate 8 = b7 ∧ (v >>> 64).truncate 8 = b8 ∧
    (v >>> 72).truncate 8 = b9 ∧ (v >>> 80).truncate 8 = b10 ∧ (v >>> 88).truncate 8 = b11 ∧
    (v >>> 96).truncate 8 = b12 ∧ (v >>> 104).truncate 8 = b13 ∧ (v >>> 112).truncate 8 = b14 ∧
    (v >>> 120).truncate 8 = b15 := by
  intro v
  simp only [v, pack64]
  bv_decide

theorem lane8_vec16 (bs : List (BitVec 8)) (off : Nat) (i : Fin 16) :
    lane8 (vec16 bs off) i = bs.getD (off + i.val) 0#8 := by
  have h := lanes_pack (bs.getD off 0#8) (bs.getD (off + 1) 0#8) (bs.getD (off + 2) 0#8)
    (bs.getD (off + 3) 0#8) (bs.getD (off + 4) 0#8) (bs.getD (off + 5) 0#8)
    (bs.getD (off + 6) 0#8) (bs.getD (off + 7) 0#8) (bs.getD (off + 8) 0#8)
    (bs.getD (off + 8 + 1) 0#8) (bs.getD (off + 8 + 2) 0#8)
    (bs.getD (off + 8 + 3) 0#8) (bs.getD (off + 8 + 4) 0#8) (bs.getD (off + 8 + 5) 0#8)
    (bs.getD (off + 8 + 6) 0#8) (bs.getD (off + 8 + 7) 0#8)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  rcases i with ⟨k, hk⟩
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
  simp only [lane8, vec16]
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15

theorem low_vec16 (bs : List (BitVec 8)) (off : Nat) :
    Low (vec16 bs off) ↔ ∃ j, j < 16 ∧ (bs.getD (off + j) 0#8).toNat < 0x20 := by
  unfold Low
  simp only [lane8_vec16]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i.val, i.isLt, hi⟩
  · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj⟩, h⟩

end SimdJson.Stage2
