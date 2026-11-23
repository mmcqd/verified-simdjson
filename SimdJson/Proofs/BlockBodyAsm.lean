import SimdJson.Proofs.Stage1AAsm
import SimdJson.Proofs.FlattenAsm
import SimdJson.Proofs.SetupLoopAsm

/-!
# One Main-Loop Block Body of `_simdjson_stage1_lut`

Composes Stage 1A (`.Lstage1a_after_nibbles → .Lstage1b`), the flatten
(`.Lstage1b → .Lflatten_done`) and the loop back-edge (`.Lflatten_done → .Lmain_loop` /
`.Ltail_check`) into a single `SepWP` theorem from `.Lstage1a_after_nibbles` to the
two exits of the loop test.
-/

namespace SimdJson.Proofs.BlockBodyAsm

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Consts SimdJson.Proofs.Stage1AAsm SimdJson.Proofs.SetupLoopAsm
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf FlattenPost Stage1BPreserved
  stage1_flatten_spec)

/-- The two `splat32` definitions agree. -/
theorem flatten_splat32_eq (x : BitVec 32) : FlattenAsm.splat32 x = NeonSteps.splat32 x := by
  unfold FlattenAsm.splat32 NeonSteps.splat32
  bv_decide

section Frame

attribute [local semireducible] SepWP

/-- Frame rule for an arbitrary postcondition: the final assertion is the unframed one
    extended by `F`. -/
theorem SepWP.frame_post {prog : Program} {target_pc : BitVec 64} {s : State}
    {P F : SepProp} {post : State → SepProp → Prop}
    (h : SepWP prog target_pc s P post) :
    SepWP prog target_pc s (P ∗ F) (fun sf Pf => ∃ P1 : SepProp, Pf = (P1 ∗ F) ∧ post sf P1) := by
  intro R hm
  rw [sepConj_assoc] at hm
  refine reaches_pc_mono (h (F ∗ R) hm) ?_
    (fun sf _ ho => False.elim (not_satisfies_false_sepConj ho))
  rintro sf _ _ ⟨P1, hmf, hp⟩
  rw [← sepConj_assoc] at hmf
  exact ⟨P1 ∗ F, hmf, P1, rfl, hp⟩

end Frame

/-- Postcondition of one block body, relative to the state `s` at `.Lstage1a_after_nibbles`. -/
structure BodyPost (lutBase outBase : BitVec 64) (bytes : Fin 64 → UInt8) (st : Stage1State)
    (baseIdx written : Nat) (arr arr' : Nat → BitVec 32) (s sf : State) : Prop where
  keep    : ∀ i, i < written → arr' i = arr i
  emitted : ∀ j (hj : j < (bitsOfU64 (stage1BlockStep bytes st).1).length),
      arr' (written + j) = BitVec.ofNat 32 (baseIdx + (bitsOfU64 (stage1BlockStep bytes st).1)[j])
  x2  : sf.readReg64 .x2 = outBase + BitVec.ofNat 64
          (4 * (written + (bitsOfU64 (stage1BlockStep bytes st).1).length))
  escaped : sf.readReg64 .x21 = encEsc (stage1BlockStep bytes st).2.escaped
  inString : sf.readReg64 .x22 = encInStr (stage1BlockStep bytes st).2.inString
  prevWasScalar : sf.readReg64 .x23 = encScalar (stage1BlockStep bytes st).2.prevWasScalar
  v14 : sf.readVReg128 14#5 = NeonSteps.splat32 (BitVec.ofNat 32 (baseIdx + 64))
  v15 : sf.readVReg128 15#5 = NeonSteps.splat32 (BitVec.ofNat 32 (baseIdx + 96))
  consts : LoopConsts lutBase sf
  sp  : sf.sp = s.sp
  x0  : sf.readReg64 .x0 = s.readReg64 .x0
  x1  : sf.readReg64 .x1 = s.readReg64 .x1
  x18 : sf.readReg64 .x18 = s.readReg64 .x18
  x19 : sf.readReg64 .x19 = s.readReg64 .x19
  x24 : sf.readReg64 .x24 = s.readReg64 .x24
  x26 : sf.readReg64 .x26 = s.readReg64 .x26
  v12 : sf.readVReg128 12#5 = s.readVReg128 12#5
  v13 : sf.readVReg128 13#5 = s.readVReg128 13#5

/-- **One block body** (`.Lstage1a_after_nibbles` → `.Lmain_loop` if `x0 <u x1`, else
    `.Ltail_check`): Stage 1A, flatten and
    the loop test. -/
theorem stage1_block_body_spec (base lutBase outBase : BitVec 64) (s : State) (F : SepProp)
    (bytes : Fin 64 → UInt8) (st : Stage1State) (baseIdx written cap : Nat)
    (arr : Nat → BitVec 32)
    (hpc : s.pc = base + Stage1Labels.stage1a_after_nibbles) (hrun : s.status = .Running)
    (hnib : NibbleVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5) (s.readVReg128 2#5)
      (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5) (s.readVReg128 6#5)
      (s.readVReg128 7#5))
    (hc : LoopConsts lutBase s)
    (hx21 : s.readReg64 .x21 = encEsc st.escaped)
    (hx22 : s.readReg64 .x22 = encInStr st.inString)
    (hx23 : s.readReg64 .x23 = encScalar st.prevWasScalar)
    (hx2 : s.readReg64 .x2 = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 (stage1BlockStep bytes st).1).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = NeonSteps.splat32 (BitVec.ofNat 32 baseIdx))
    (hv15 : s.readVReg128 15#5 = NeonSteps.splat32 (BitVec.ofNat 32 (baseIdx + 32))) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then base + Stage1Labels.main_loop else base + Stage1Labels.tail_check) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr ∗ F)
      (fun sf Pf => ∃ arr' : Nat → BitVec 32,
        (Pf ⊢ stage1LutMem lutBase ∗ u32Buf outBase cap arr' ∗ F) ∧
        BodyPost lutBase outBase bytes st baseIdx written arr arr' s sf) := by
  refine SepWP.seq (stage1a_spec base lutBase s _ bytes st hpc hrun hnib hc hx21 hx22 hx23) ?_
  intro sm Pm hpcm hrunm hmid
  obtain ⟨⟨hmask, hesc, hins, hpws, hcm, hspA, hgA, hvA⟩, hentA⟩ := hmid
  have gA : ∀ r, r ∈ keptGprs → sm.readReg64 r = s.readReg64 r := hgA
  have vA : ∀ i, i ∈ keptVregs → sm.readVReg128 i = s.readVReg128 i := hvA
  have hfl := SepWP.frame_post (F := F) (stage1_flatten_spec base lutBase outBase
    (stage1BlockStep bytes st).1 baseIdx written cap arr sm hrunm hpcm hmask
    ((gA _ (by simp [keptGprs])).trans hx2) hcap
    ((vA 14#5 (by decide)).trans (hv14.trans (flatten_splat32_eq _).symm))
    ((vA 15#5 (by decide)).trans (hv15.trans (flatten_splat32_eq _).symm))
    hcm.x28 hcm.x27 hcm.x30 hcm.x20 hcm.x29 hcm.x25)
  rw [sepConj_assoc] at hfl
  refine SepWP.weaken_pre hentA ?_
  refine SepWP.seq hfl ?_
  intro sn Pn hpcn hrunn hmid2
  obtain ⟨P1, rfl, arr', rfl, hkeep, hemit, hx2n, hpres⟩ := hmid2
  obtain ⟨b0, b1, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, bsp, c8, c9,
    c10, c11, c12, c13, c14, c15, c24, c25, c26, c27, c28, c29, c30, c31⟩ := hpres
  have hcn : LoopConsts lutBase sn :=
    ⟨c8.trans hcm.v8, c9.trans hcm.v9, c10.trans hcm.v10, c11.trans hcm.v11, c24.trans hcm.v24,
      c25.trans hcm.v25, c26.trans hcm.v26, c27.trans hcm.v27, c28.trans hcm.v28,
      c29.trans hcm.v29, c30.trans hcm.v30, c31.trans hcm.v31, b25.trans hcm.x25,
      b29.trans hcm.x29, b28.trans hcm.x28, b27.trans hcm.x27, b30.trans hcm.x30,
      b20.trans hcm.x20⟩
  have e0 : sn.readReg64 .x0 = s.readReg64 .x0 := b0.trans (gA _ (by simp [keptGprs]))
  have e1 : sn.readReg64 .x1 = s.readReg64 .x1 := b1.trans (gA _ (by simp [keptGprs]))
  rw [← e0, ← e1]
  refine SepWP.mono (stage1_flatten_done_spec base sn _ hpcn hrunn) ?_
  intro sf Pf _ _ hfin
  obtain ⟨hdone, hentf⟩ := hfin
  have hcf := loopConsts_of_donePost hcn hdone
  obtain ⟨h14, h15, hspD, hgD, hvD⟩ := hdone
  have gD : ∀ r, r ∈ allGprs → sf.readReg64 r = sn.readReg64 r := hgD
  have vD : ∀ i, i ∈ doneVregs → sf.readVReg128 i = sn.readVReg128 i := hvD
  rw [sepConj_assoc] at hentf
  refine ⟨arr', hentf, ?_⟩
  exact
    { keep := hkeep
      emitted := hemit
      x2 := (gD _ (by simp [allGprs])).trans hx2n
      escaped := ((gD _ (by simp [allGprs])).trans b21).trans hesc
      inString := ((gD _ (by simp [allGprs])).trans b22).trans hins
      prevWasScalar := ((gD _ (by simp [allGprs])).trans b23).trans hpws
      v14 := by
        rw [h14, c14, vA 14#5 (by decide), hv14, add4s_splat32, ← BitVec.ofNat_add]
      v15 := by
        rw [h15, c15, vA 15#5 (by decide), hv15, add4s_splat32, ← BitVec.ofNat_add]
      consts := hcf
      sp := (hspD.trans bsp).trans hspA
      x0 := (gD _ (by simp [allGprs])).trans e0
      x1 := (gD _ (by simp [allGprs])).trans e1
      x18 := ((gD _ (by simp [allGprs])).trans b18).trans (gA _ (by simp [keptGprs]))
      x19 := ((gD _ (by simp [allGprs])).trans b19).trans (gA _ (by simp [keptGprs]))
      x24 := ((gD _ (by simp [allGprs])).trans b24).trans (gA _ (by simp [keptGprs]))
      x26 := ((gD _ (by simp [allGprs])).trans b26).trans (gA _ (by simp [keptGprs]))
      v12 := ((vD 12#5 (by decide)).trans c12).trans (vA 12#5 (by decide))
      v13 := ((vD 13#5 (by decide)).trans c13).trans (vA 13#5 (by decide)) }

/-- Block body, back-edge taken (`x0 <u x1`): control returns to `.Lmain_loop`. -/
theorem stage1_block_body_loop_spec (base lutBase outBase : BitVec 64) (s : State) (F : SepProp)
    (bytes : Fin 64 → UInt8) (st : Stage1State) (baseIdx written cap : Nat)
    (arr : Nat → BitVec 32)
    (hpc : s.pc = base + Stage1Labels.stage1a_after_nibbles) (hrun : s.status = .Running)
    (hnib : NibbleVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5) (s.readVReg128 2#5)
      (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5) (s.readVReg128 6#5)
      (s.readVReg128 7#5))
    (hc : LoopConsts lutBase s)
    (hx21 : s.readReg64 .x21 = encEsc st.escaped)
    (hx22 : s.readReg64 .x22 = encInStr st.inString)
    (hx23 : s.readReg64 .x23 = encScalar st.prevWasScalar)
    (hx2 : s.readReg64 .x2 = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 (stage1BlockStep bytes st).1).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = NeonSteps.splat32 (BitVec.ofNat 32 baseIdx))
    (hv15 : s.readVReg128 15#5 = NeonSteps.splat32 (BitVec.ofNat 32 (baseIdx + 32)))
    (hlt : (s.readReg64 .x0).ult (s.readReg64 .x1) = true) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.main_loop) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr ∗ F)
      (fun sf Pf => ∃ arr' : Nat → BitVec 32,
        (Pf ⊢ stage1LutMem lutBase ∗ u32Buf outBase cap arr' ∗ F) ∧
        BodyPost lutBase outBase bytes st baseIdx written arr arr' s sf) := by
  have h := stage1_block_body_spec base lutBase outBase s F bytes st baseIdx written cap arr
    hpc hrun hnib hc hx21 hx22 hx23 hx2 hcap hv14 hv15
  rw [hlt] at h
  exact h

/-- Block body, loop exit (`¬ x0 <u x1`): control falls through to `.Ltail_check`. -/
theorem stage1_block_body_exit_spec (base lutBase outBase : BitVec 64) (s : State) (F : SepProp)
    (bytes : Fin 64 → UInt8) (st : Stage1State) (baseIdx written cap : Nat)
    (arr : Nat → BitVec 32)
    (hpc : s.pc = base + Stage1Labels.stage1a_after_nibbles) (hrun : s.status = .Running)
    (hnib : NibbleVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5) (s.readVReg128 2#5)
      (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5) (s.readVReg128 6#5)
      (s.readVReg128 7#5))
    (hc : LoopConsts lutBase s)
    (hx21 : s.readReg64 .x21 = encEsc st.escaped)
    (hx22 : s.readReg64 .x22 = encInStr st.inString)
    (hx23 : s.readReg64 .x23 = encScalar st.prevWasScalar)
    (hx2 : s.readReg64 .x2 = outBase + BitVec.ofNat 64 (4 * written))
    (hcap : written + (bitsOfU64 (stage1BlockStep bytes st).1).length + 8 ≤ cap)
    (hv14 : s.readVReg128 14#5 = NeonSteps.splat32 (BitVec.ofNat 32 baseIdx))
    (hv15 : s.readVReg128 15#5 = NeonSteps.splat32 (BitVec.ofNat 32 (baseIdx + 32)))
    (hge : (s.readReg64 .x0).ult (s.readReg64 .x1) = false) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check) s
      (stage1LutMem lutBase ∗ u32Buf outBase cap arr ∗ F)
      (fun sf Pf => ∃ arr' : Nat → BitVec 32,
        (Pf ⊢ stage1LutMem lutBase ∗ u32Buf outBase cap arr' ∗ F) ∧
        BodyPost lutBase outBase bytes st baseIdx written arr arr' s sf) := by
  have h := stage1_block_body_spec base lutBase outBase s F bytes st baseIdx written cap arr
    hpc hrun hnib hc hx21 hx22 hx23 hx2 hcap hv14 hv15
  rw [hge] at h
  exact h

end SimdJson.Proofs.BlockBodyAsm
