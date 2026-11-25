import SimdJson.Proofs.Stage1Final
import SimdJson.Proofs.FlattenAsm
import SimdJson.Proofs.SetupLoopAsm
import SimdJson.Proofs.TailCopyAsm

/-!
# The Ring Drain and the Return of `_simdjson_stage1_lut`

After the last block, `.Ldrain_ring` (`mov x14, #4`) runs `.Ldrain_loop` four times: each
iteration pops one ring slot (drain-loop head), flattens it with the dense LUT path
(`drain_dense_spec`), bumps `v14`/`v15` by 64 and decrements `x14` (drain-loop tail). Then
`.Lfinish` computes the return value and returns.

* `drain_step_spec`: one drain iteration, `DrainState … k → DrainState … (k + 1)`.
* `drain_spec`: `.Ldrain_ring → .Lfinish`, `DrainState … 0 → DrainState … 4`.
* `drain_finish_spec`: `.Ldrain_ring → ret`.
-/

namespace SimdJson.Proofs.DrainAsm

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Utf8State SimdJson.Proofs.Stage1Ring SimdJson.Proofs.Stage1Final
open SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.SetupLoopAsm
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf FlattenPost DrainPreserved drain_dense_spec)
open SimdJson.Proofs.TailCopyAsm (finish_spec CalleeSaved calleeSavedPreserved frameSlots)

section Frame

attribute [local semireducible] SepWP

/-- Frame rule for an arbitrary postcondition. -/
private theorem SepWP.frame_post {prog : Program} {target_pc : BitVec 64} {s : State}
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

/-- `DrainState` only reads `sp`, `x2`, `x16`, `x18`, `x22`, `x24`, `x28`, `v12..v15`. -/
private theorem drainState_transfer {input : ByteArray} {lut out spv x18v : BitVec 64}
    {n k : Nat} {arr : Nat → BitVec 32} {r : Fin 4 → BitVec 64} {s sf : State}
    (h : DrainState input lut out spv x18v n k arr r s)
    (hsp : sf.sp = s.sp) (hg : GprsEq drainGprs s sf) (hv : VregsEq allVregs s sf) :
    DrainState input lut out spv x18v n k arr r sf := by
  have g : ∀ q, q ∈ drainGprs → sf.readReg64 q = s.readReg64 q := hg
  have v : ∀ i, i ∈ allVregs → sf.readVReg128 i = s.readVReg128 i := hv
  refine ⟨hsp.trans h.sp, (g _ (by simp [drainGprs])).trans h.x18,
    (g _ (by simp [drainGprs])).trans h.x28,
    (g _ (by simp [drainGprs])).trans h.inString, ?_,
    (g _ (by simp [drainGprs])).trans h.x16, h.slots,
    (v 14#5 (by decide)).trans h.v14, (v 15#5 (by decide)).trans h.v15,
    (g _ (by simp [drainGprs])).trans h.x2, h.written⟩
  rw [v 12#5 (by decide), v 13#5 (by decide), g _ (by simp [drainGprs])]
  exact h.utf8

private theorem x14_ne_iff (k : Nat) (hk : k < 4) :
    (BitVec.ofNat 64 (4 - k) - 1#64 ≠ 0#64) ↔ k + 1 < 4 := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem x14_dec (k : Nat) (hk : k < 4) :
    BitVec.ofNat 64 (4 - k) - 1#64 = BitVec.ofNat 64 (4 - (k + 1)) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- **One drain iteration** (`.Ldrain_loop` → `.Ldrain_loop` if `k + 1 < 4`, else `.Lfinish`). -/
theorem drain_step_spec (base : BitVec 64) (s : State) (F : SepProp) (input : ByteArray)
    (lut out spv x18v : BitVec 64) (n k cap : Nat) (arr : Nat → BitVec 32)
    (r : Fin 4 → BitVec 64) (hk : k < 4)
    (hpc : s.pc = base + Stage1Labels.drain_loop) (hrun : s.status = .Running)
    (hd : DrainState input lut out spv x18v n k arr r s)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 (4 - k))
    (hn : n ≤ numBlocks input)
    (halign : spv &&& 0xf#64 = 0#64) (hcap : input.size + 8 ≤ cap) :
    SepWP (stage1WordsProgram base)
      (if k + 1 < 4 then base + Stage1Labels.drain_loop else base + Stage1Labels.finish) s
      (ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ F)
      (fun sf Pf => ∃ arr' : Nat → BitVec 32,
        (Pf ⊢ ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗ F) ∧
        DrainState input lut out spv x18v n (k + 1) arr' r sf ∧
        sf.readReg64 .x14 = BitVec.ofNat 64 (4 - (k + 1))) := by
  have hi : (n + k) % 4 < 4 := Nat.mod_lt _ (by omega)
  have hslot : r ⟨(n + k) % 4, hi⟩ = ringMask input (n + k) := hd.slots ⟨k, hk⟩
  refine SepWP.seq (drain_loop_head_spec base s (stage1LutMem lut ∗ u32Buf out cap arr ∗ F) spv r
    ⟨(n + k) % 4, hi⟩ hpc hrun hd.sp halign hd.x16) ?_
  rintro sm Pm hpcm hrunm ⟨⟨hx10, hx16m, hspm, _, hgm, hvm⟩, hentm⟩
  have gm : ∀ q, q ∈ drainHeadGprs → sm.readReg64 q = s.readReg64 q := hgm
  have vm : ∀ i, i ∈ allVregs → sm.readVReg128 i = s.readVReg128 i := hvm
  have hcapf := flatten_cap input cap (n + k) hcap (by omega)
  rw [← hslot] at hcapf
  have hfl := SepWP.frame_post (F := ringMem spv r ∗ F) (drain_dense_spec base lut out
    (r ⟨(n + k) % 4, hi⟩) (baseIdxOf (n + k)) (stage1Blocks input (n + k - 4)).1.length cap arr sm
    hrunm hpcm hx10 ((gm _ (by simp [drainHeadGprs])).trans hd.x2) hcapf
    ((vm 14#5 (by decide)).trans hd.v14) ((gm _ (by simp [drainHeadGprs])).trans hd.x28))
  have heq1 : ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ F =
      (stage1LutMem lut ∗ u32Buf out cap arr) ∗ (ringMem spv r ∗ F) := by ac_rfl
  refine SepWP.weaken_pre (heq1 ▸ hentm) ?_
  refine SepWP.seq hfl ?_
  rintro sn Pn hpcn hrunn ⟨P1, rfl, arr', rfl, hkeep, hemit, hx2n, hpres⟩
  obtain ⟨p14, p16, p18, p19, p22, p24, p28, psp, p12, p13, pv14, pv15⟩ := hpres
  have hx14n : sn.readReg64 .x14 = BitVec.ofNat 64 (4 - k) :=
    (p14.trans (gm _ (by simp [drainHeadGprs]))).trans hx14
  have ht := drain_loop_tail_spec base sn
    ((stage1LutMem lut ∗ u32Buf out cap arr') ∗ (ringMem spv r ∗ F)) hpcn hrunn
  have htgt : (if BitVec.ofNat 64 (4 - k) - 1#64 ≠ 0#64 then base + Stage1Labels.drain_loop
        else base + Stage1Labels.finish) =
      (if k + 1 < 4 then base + Stage1Labels.drain_loop else base + Stage1Labels.finish) := by
    by_cases h3 : k + 1 < 4
    · rw [if_pos ((x14_ne_iff k hk).2 h3), if_pos h3]
    · rw [if_neg (fun h => h3 ((x14_ne_iff k hk).1 h)), if_neg h3]
  rw [hx14n, htgt] at ht
  refine SepWP.mono ht ?_
  rintro sf Pf _ _ ⟨⟨hbump, hx14f, hspf, hgf, hvf⟩, hentf⟩
  have gf : ∀ q, q ∈ drainGprs → sf.readReg64 q = sn.readReg64 q := hgf
  have vf : ∀ i, i ∈ drainTailVregs → sf.readVReg128 i = sn.readVReg128 i := hvf
  have heq2 : (stage1LutMem lut ∗ u32Buf out cap arr') ∗ (ringMem spv r ∗ F) =
      ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗ F := by ac_rfl
  refine ⟨arr', heq2 ▸ hentf, ?_, by rw [hx14f, hx14n]; exact x14_dec k hk⟩
  have h14n : sn.readVReg128 14#5 = splat32 (baseIdxOf (n + k)) :=
    (pv14.trans (vm 14#5 (by decide))).trans hd.v14
  have h15n : sn.readVReg128 15#5 = splat32 (baseIdxOf (n + k) + 32#32) :=
    (pv15.trans (vm 15#5 (by decide))).trans hd.v15
  obtain ⟨f14, f15⟩ := hbump.splat rfl h14n h15n
  rw [← baseIdxOf_succ] at f14 f15
  have hspn : sn.sp = s.sp := by
    have := psp
    simp only [State.readReg64_sp] at this
    exact this.trans hspm
  refine hd.advance (sf := sf) (arr' := arr') hk rfl
    (hspf.trans (hspn.trans hd.sp))
    (((gf _ (by simp [drainGprs])).trans p18).trans (gm _ (by simp [drainHeadGprs])) |>.trans hd.x18)
    (((gf _ (by simp [drainGprs])).trans p28).trans (gm _ (by simp [drainHeadGprs])) |>.trans hd.x28)
    (((gf _ (by simp [drainGprs])).trans p22).trans (gm _ (by simp [drainHeadGprs])))
    (((gf _ (by simp [drainGprs])).trans p24).trans (gm _ (by simp [drainHeadGprs])))
    (((vf 12#5 (by decide)).trans p12).trans (vm 12#5 (by decide)))
    (((vf 13#5 (by decide)).trans p13).trans (vm 13#5 (by decide)))
    (((gf _ (by simp [drainGprs])).trans p16).trans (hx16m.trans (ringIdx_advance (n + k))))
    f14 f15
    ((gf _ (by simp [drainGprs])).trans hx2n) hkeep hemit

/-- **The ring drain** (`.Ldrain_ring` → `.Lfinish`): four drain iterations. -/
theorem drain_spec (base : BitVec 64) (s : State) (F : SepProp) (input : ByteArray)
    (lut out spv x18v : BitVec 64) (n cap : Nat) (arr : Nat → BitVec 32) (r : Fin 4 → BitVec 64)
    (hpc : s.pc = base + Stage1Labels.drain_ring) (hrun : s.status = .Running)
    (hd : DrainState input lut out spv x18v n 0 arr r s)
    (hn : n ≤ numBlocks input)
    (halign : spv &&& 0xf#64 = 0#64) (hcap : input.size + 8 ≤ cap) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.finish) s
      (ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ F)
      (fun sf Pf => ∃ arr' : Nat → BitVec 32,
        (Pf ⊢ ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗ F) ∧
        DrainState input lut out spv x18v n 4 arr' r sf) := by
  refine SepWP.seq (drain_ring_entry_spec base s _ hpc hrun) ?_
  rintro s0 P0 hpc0 hrun0 ⟨⟨hx140, hsp0, _, hg0, hv0⟩, hent0⟩
  have hd0 := drainState_transfer hd hsp0 hg0 hv0
  refine SepWP.weaken_pre hent0 ?_
  have h0 := drain_step_spec base s0 F input lut out spv x18v n 0 cap arr r (by decide) hpc0 hrun0
    hd0 (by rw [hx140]) hn halign hcap
  rw [if_pos (by decide)] at h0
  refine SepWP.seq h0 ?_
  rintro s1 P1 hpc1 hrun1 ⟨arr1, hent1, hd1, hx141⟩
  refine SepWP.weaken_pre hent1 ?_
  have h1 := drain_step_spec base s1 F input lut out spv x18v n 1 cap arr1 r (by decide) hpc1 hrun1
    hd1 hx141 hn halign hcap
  rw [if_pos (by decide)] at h1
  refine SepWP.seq h1 ?_
  rintro s2 P2 hpc2 hrun2 ⟨arr2, hent2, hd2, hx142⟩
  refine SepWP.weaken_pre hent2 ?_
  have h2 := drain_step_spec base s2 F input lut out spv x18v n 2 cap arr2 r (by decide) hpc2 hrun2
    hd2 hx142 hn halign hcap
  rw [if_pos (by decide)] at h2
  refine SepWP.seq h2 ?_
  rintro s3 P3 hpc3 hrun3 ⟨arr3, hent3, hd3, hx143⟩
  refine SepWP.weaken_pre hent3 ?_
  have h3 := drain_step_spec base s3 F input lut out spv x18v n 3 cap arr3 r (by decide) hpc3 hrun3
    hd3 hx143 hn halign hcap
  rw [if_neg (by decide)] at h3
  refine SepWP.mono h3 ?_
  rintro sf Pf _ _ ⟨arr4, hent4, hd4, _⟩
  exact ⟨arr4, hent4, hd4⟩

/-- **Drain + return** (`.Ldrain_ring` → `ret`): everything after the last block. `out` is
    read back from its stack slot `[sp + 296]` to compute the index count. -/
theorem drain_finish_spec (base : BitVec 64) (s : State) (F : SepProp) (input : ByteArray)
    (lut out spi spv x18v : BitVec 64) (cap : Nat) (arr : Nat → BitVec 32)
    (r : Fin 4 → BitVec 64) (c : CalleeSaved)
    (hpc : s.pc = base + Stage1Labels.drain_ring) (hrun : s.status = .Running)
    (hd : DrainState input lut out spv x18v (numBlocks input) 0 arr r s)
    (hspv : spv = spi - 304#64) (halign : spv &&& 0xf#64 = 0#64)
    (hsize : input.size < 2 ^ 32) (hcap : input.size + 8 ≤ cap) :
    SepWP (stage1WordsProgram base) c.x30 s
      (ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗
        ((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c ∗ F)
      (fun sf Pf => ∃ arr' : Nat → BitVec 32,
        (Pf ⊢ ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗
          ((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c ∗ F) ∧
        sf.readReg64 .x0 = stage1Ret input ∧
        (∀ j (hj : j < (stage1IndexGlobal input).indices.size),
          arr' j = BitVec.ofNat 32 ((stage1IndexGlobal input).indices[j])) ∧
        sf.sp = spi ∧ sf.readReg64 .x18 = x18v ∧ calleeSavedPreserved c sf) := by
  refine SepWP.seq (drain_spec base s (((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c ∗ F) input lut
    out spv x18v (numBlocks input) cap arr r hpc hrun hd (Nat.le_refl _) halign hcap) ?_
  rintro sm Pm hpcm hrunm ⟨arr', hentm, hdm⟩
  have hw := written_eq_indices input arr' hdm.written_final
  have hfin := SepWP.frame_sepPost
    (F := ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗ F)
    (finish_spec base sm input lut out spi spv x18v arr' r c hsize hspv halign hpcm hrunm hdm)
  have heq1 : ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗
        ((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c ∗ F =
      (((spv + 296#64) ↦₆₄ out) ∗ frameSlots spv c) ∗
        (ringMem spv r ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗ F) := by ac_rfl
  refine SepWP.weaken_pre (heq1 ▸ hentm) ?_
  refine SepWP.mono hfin ?_
  rintro sf Pf _ _ ⟨⟨hx0, hsp, hx18, hcs⟩, hentf⟩
  exact ⟨arr', heq1 ▸ hentf, hx0, hw, hsp, hx18, hcs⟩

end SimdJson.Proofs.DrainAsm
