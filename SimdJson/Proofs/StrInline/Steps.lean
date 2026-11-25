import SimdJson.Proofs.Stage2StrHandlers

/-!
# Stage 2 strings, inline copy: step lemmas and lane facts

Step wrappers for the instructions of the inline half of the `STRING` macro that `sym_block`
does not handle (vector loads and stores, `umin.16b`), and the lane facts behind `Inv.v25`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.NeonSteps (lane8 splat8)

/-! ## `umin.16b` -/

/-- `umin.16b vd, vn, vm`. -/
def umin16I (vn vm : BitVec 128) : BitVec 128 :=
  match evalSimdThreeSameExt true true 0#2 0b01101#5 0#128 vn vm with
  | .ok v => v
  | .error _ => 0#128

theorem exec_umin16I (svc : State → State) (rm rn rd : BitVec 5) (s : State) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 rm 0b01101#5 rn rd) s =
      (s.writeVReg128 rd (umin16I (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := rfl

theorem step_umin16_at {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true true 0#2 rm 0b01101#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (umin16I a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hn hm hk
  exact SimdJson.Proofs.NeonSteps.step_neon_vreg hpc hrun hfetch
    (fun svc => exec_umin16I svc rm rn rd s) (by rw [BitVec.add_assoc]) hnext

theorem step_orr16_at {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 2#2 rm 0b00011#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (a ||| b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hn hm hk
  exact SimdJson.Proofs.NeonSteps.step_orr16 hpc hrun hfetch (by rw [BitVec.add_assoc]) hnext

theorem intToSimdLane_min8I (x y : BitVec 128) :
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

theorem umin16_eq_zip (a b : BitVec 128) :
    umin16I a b = zipSimdLanes true 8 a b (fun x y =>
      intToSimdLane 8 (min (simdLaneUInt 8 x) (simdLaneUInt 8 y))) := rfl

/-- Lane `i` of `umin.16b` is the smaller lane. -/
theorem lane8_umin16I (a b : BitVec 128) (i : Fin 16) :
    lane8 (umin16I a b) i = if lane8 a i ≤ lane8 b i then lane8 a i else lane8 b i := by
  rw [umin16_eq_zip, SimdJson.Proofs.NeonSteps.lane8_zipSimdLanes, intToSimdLane_min8I]
  generalize lane8 a i = x
  generalize lane8 b i = y
  by_cases h : x ≤ y
  · rw [if_pos h]
    have : ((x.zeroExtend 128 &&& 255#128).ule (y.zeroExtend 128 &&& 255#128)) = true := by
      bv_decide
    rw [if_pos this]; bv_decide
  · rw [if_neg h]
    have : ((x.zeroExtend 128 &&& 255#128).ule (y.zeroExtend 128 &&& 255#128)) = false := by
      bv_decide
    rw [this]; simp only [Bool.false_eq_true, if_false]; bv_decide

theorem lane8_umin16_lt (a b : BitVec 128) (i : Fin 16) :
    (lane8 (umin16I a b) i).toNat < 0x20 ↔ (lane8 a i).toNat < 0x20 ∨ (lane8 b i).toNat < 0x20 := by
  rw [lane8_umin16I]
  split
  · rename_i h; have := BitVec.le_def.mp h; omega
  · rename_i h; have := BitVec.not_le.mp h; have := BitVec.lt_def.mp this; omega

theorem lane8_or (a b : BitVec 128) (i : Fin 16) :
    lane8 (a ||| b) i = lane8 a i ||| lane8 b i := by
  simp only [lane8]
  ext j hj; simp [BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_ushiftRight]

/-- Byte `i` of a 128-bit value assembled from two little-endian reads of a byte list. -/
theorem lane8_readLE2 (bs : List (BitVec 8)) (o : Nat) (i : Fin 16) :
    lane8 (ByteSlice.readLE bs (o + 8) 8 ++ ByteSlice.readLE bs o 8) i = bs.getD (o + i.val) 0#8 := by
  rw [SimdJson.Proofs.NeonSteps.lane8_append]
  have hx : ∀ (v : BitVec 64) (j : Nat), (v >>> (j * 8)).truncate 8 = v.extractLsb' (8 * j) 8 := by
    intro v j
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mul_comm]
  split
  · rename_i h
    rw [hx, ByteSlice.extractLsb'_readLE bs o 8 _ (by omega), if_pos h]
  · rename_i h
    rw [hx, ByteSlice.extractLsb'_readLE bs (o + 8) 8 _ (by omega), if_pos (by omega)]
    congr 1; omega

/-! ## Vector loads and stores -/

/-- `ldp qt1, qt2, [xn, #imm]`. -/
theorem step_ldpq {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt1 rt2 rn : BitVec 5} {v1 v2 v3 v4 : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.ldpSimd .Q128 rt1 rt2 (.Offset (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a)
    (h1 : SepLoad64 (a + imm) P v1) (h2 : SepLoad64 (a + imm + 8#64) P v2)
    (h3 : SepLoad64 (a + imm + 16#64) P v3) (h4 : SepLoad64 (a + imm + 16#64 + 8#64) P v4)
    (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      (((s.writeVReg128 rt1 (v2 ++ v1)).writeVReg128 rt2 (v4 ++ v3)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldpSimd128 (ea := a + imm) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) rfl rfl rfl h1 h2 h3 h4 ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `stp qt1, qt2, [xn]`. -/
theorem step_stpq {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P1 P2 P3 P4 : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt1 rt2 rn : BitVec 5}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.stpSimd .Q128 rt1 rt2 (.Offset (.gpr rn) 0#64)))
    (hrn : s.readReg64 (.gpr rn) = a)
    (h1 : SepStore64 a ((s.readVReg128 rt1).extractLsb' 0 64) P P1)
    (h2 : SepStore64 (a + 8#64) ((s.readVReg128 rt1).extractLsb' 64 64) P1 P2)
    (h3 : SepStore64 (a + 16#64) ((s.readVReg128 rt2).extractLsb' 0 64) P2 P3)
    (h4 : SepStore64 (a + 16#64 + 8#64) ((s.readVReg128 rt2).extractLsb' 64 64) P3 P4)
    (hk : k + 4#64 = k')
    (hnext : ∀ m' : Memory, SepWP prog target_pc ((s.setPC (base + k')).setMem m') P4 post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_stpSimd128 (ea := a) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) rfl rfl rfl rfl rfl rfl rfl h1 h2 h3 h4 ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `str wt, [xn], #4`. -/
theorem step_str32_post4 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt rn : BitVec 5} {v : BitVec 32}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.str .W32 (.gpr rt) (.PostIndex (.gpr rn) 4#64)))
    (hrn : s.readReg64 (.gpr rn) = a) (hv : s.readReg32 (.gpr rt) = v)
    (hstore : SepStore32 a v P P') (hk : k + 4#64 = k')
    (hnext : ∀ m' : Memory, SepWP prog target_pc
      (((s.writeReg64 (.gpr rn) (a + 4#64)).setPC (base + k')).setMem m') P' post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_str32 (ea := a) (wb := some (.gpr rn, a + 4#64)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hv hstore ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

/-- `strb wzr, [xn, xm]`. -/
theorem step_strb_zr_reg {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a b : BitVec 64} {rn rm : BitVec 5}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.str .B8 .xzr (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)))
    (hrn : s.readReg64 (.gpr rn) = a) (hrm : s.readReg64 (.gpr rm) = b)
    (hstore : SepStore8 (a + b) 0#8 P P') (hk : k + 4#64 = k')
    (hnext : ∀ m' : Memory, SepWP prog target_pc ((s.setPC (base + k')).setMem m') P' post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_str8 (ea := a + b) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn, hrm, extendVal]) (by simp) hstore ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

end SimdJson.Stage2
