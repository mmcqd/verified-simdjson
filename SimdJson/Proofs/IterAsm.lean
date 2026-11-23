import SimdJson.Proofs.Stage1LoopDefs
import SimdJson.Proofs.Stage1Bridge
import SimdJson.Proofs.BlockBodyAsm
import SimdJson.Proofs.Stage1Top

/-!
# One Main-Loop Iteration of `_simdjson_stage1_lut`

Composes the per-block `SepWP` theorems into "one iteration preserves the loop invariant
`LoopState`":

* `stage1_process_block_spec` — `.Lprocess_block` to the loop test, with a block
  already in `v0..v3`;
* `stage1_full_iter_spec` — a full 64-byte block from the loop head (`.Lmain_loop`);
* `stage1_tail_iter_spec` — the space-padded tail block from `.Ltail_check`.
-/

namespace SimdJson.Proofs.IterAsm

open Arm64 ProofLib SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Stage1Compose SimdJson.Proofs.Stage1Loop SimdJson.Proofs.Stage1Bridge
open SimdJson.Proofs.Stage1AAsm (NibbleVecs)
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Buf)
open SimdJson.Proofs.TailCopyAsm (bytesAt padBlock blockChunk padBlock_length
  stage1_tail_check_tail_spec tailKeptGprs keptVregs)
open SimdJson.Proofs.SetupLoopAsm (stage1_load_block_spec lane8_blockChunk loadGprs loadVregs)
open SimdJson.Proofs.Utf8Asm (utf8_block_spec utf8KeptGprs utf8KeptVregs)
open SimdJson.Proofs.BlockBodyAsm (stage1_block_body_spec)

/-! ## Pure bookkeeping -/

/-- One unfolding of the block model. -/
theorem stage1Blocks_succ (input : ByteArray) (n : Nat) :
    stage1Blocks input (n + 1) =
      ((stage1Blocks input n).1 ++
          (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).map
            (64 * n + ·),
        (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2) := rfl

/-- One unfolding of the block model: emitted indices. -/
theorem stage1Blocks_succ_fst (input : ByteArray) (n : Nat) :
    (stage1Blocks input (n + 1)).1 =
      (stage1Blocks input n).1 ++
        (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).map
          (64 * n + ·) :=
  congrArg Prod.fst (stage1Blocks_succ input n)

/-- One unfolding of the block model: carried scanner state. -/
theorem stage1Blocks_succ_snd (input : ByteArray) (n : Nat) :
    (stage1Blocks input (n + 1)).2 =
      (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).2 := by
  have h := stage1Blocks_succ input n
  generalize stage1BlockStep (blockBytes input n) (stage1Blocks input n).2 = r at h ⊢
  rw [h]

/-- The output buffer after one more block holds the extended index list. -/
theorem written_step (idx bits : List Nat) (b : Nat) (arr arr' : Nat → BitVec 32)
    (hw : ∀ j (hj : j < idx.length), arr j = BitVec.ofNat 32 idx[j])
    (hk : ∀ i, i < idx.length → arr' i = arr i)
    (he : ∀ j (hj : j < bits.length), arr' (idx.length + j) = BitVec.ofNat 32 (b + bits[j])) :
    ∀ j (hj : j < (idx ++ bits.map (b + ·)).length),
      arr' j = BitVec.ofNat 32 (idx ++ bits.map (b + ·))[j] := by
  intro j hj
  rw [List.getElem_append]
  split
  · next h => rw [hk j h, hw j h]
  · next h =>
    have hj' : j - idx.length < bits.length := by
      rw [List.length_append, List.length_map] at hj
      omega
    have h1 := he (j - idx.length) hj'
    rw [show idx.length + (j - idx.length) = j by omega] at h1
    rw [h1, List.getElem_map]

/-- The loop invariant only reads `sp`, `x2`, `x18..x25`, `x27..x30` and `v8..v15`,
    `v24..v31`: it transfers to any state that agrees on them. -/
theorem loopState_transfer {input : ByteArray} {lut out spv x18v : BitVec 64} {n : Nat}
    {arr : Nat → BitVec 32} {s sf : State}
    (h : LoopState input lut out spv x18v n arr s) (hsp : sf.sp = s.sp)
    (hg : ∀ r, r ∈ tailKeptGprs → sf.readReg64 r = s.readReg64 r)
    (hv : ∀ i, i ∈ keptVregs → sf.readVReg128 i = s.readVReg128 i) :
    LoopState input lut out spv x18v n arr sf where
  consts :=
    { v8 := (hv _ (by decide)).trans h.consts.v8
      v9 := (hv _ (by decide)).trans h.consts.v9
      v10 := (hv _ (by decide)).trans h.consts.v10
      v11 := (hv _ (by decide)).trans h.consts.v11
      v24 := (hv _ (by decide)).trans h.consts.v24
      v25 := (hv _ (by decide)).trans h.consts.v25
      v26 := (hv _ (by decide)).trans h.consts.v26
      v27 := (hv _ (by decide)).trans h.consts.v27
      v28 := (hv _ (by decide)).trans h.consts.v28
      v29 := (hv _ (by decide)).trans h.consts.v29
      v30 := (hv _ (by decide)).trans h.consts.v30
      v31 := (hv _ (by decide)).trans h.consts.v31
      x25 := (hg _ (by simp [tailKeptGprs])).trans h.consts.x25
      x29 := (hg _ (by simp [tailKeptGprs])).trans h.consts.x29
      x28 := (hg _ (by simp [tailKeptGprs])).trans h.consts.x28
      x27 := (hg _ (by simp [tailKeptGprs])).trans h.consts.x27
      x30 := (hg _ (by simp [tailKeptGprs])).trans h.consts.x30
      x20 := (hg _ (by simp [tailKeptGprs])).trans h.consts.x20 }
  sp := hsp.trans h.sp
  x18 := (hg _ (by simp [tailKeptGprs])).trans h.x18
  x19 := (hg _ (by simp [tailKeptGprs])).trans h.x19
  escaped := (hg _ (by simp [tailKeptGprs])).trans h.escaped
  inString := (hg _ (by simp [tailKeptGprs])).trans h.inString
  prevWasScalar := (hg _ (by simp [tailKeptGprs])).trans h.prevWasScalar
  x2 := (hg _ (by simp [tailKeptGprs])).trans h.x2
  written := h.written
  v14 := (hv _ (by decide)).trans h.v14
  v15 := (hv _ (by decide)).trans h.v15
  utf8 := by
    rw [hv 12#5 (by decide), hv 13#5 (by decide), hg .x24 (by simp [tailKeptGprs])]
    exact h.utf8

/-! ## A. `.Lprocess_block` to the loop test -/

/-- **One block, from `.Lprocess_block`** (→ `.Lmain_loop` / `.Ltail_check`): with block `n`
    in `v0..v3`, UTF-8 validation, Stage 1A, the flatten and the loop test re-establish the
    loop invariant for `n + 1`. `x0`, `x1`, `x26` are unchanged. -/
theorem stage1_process_block_spec (base lut out spv x18v : BitVec 64) (s : State) (F : SepProp)
    (input : ByteArray) (n cap : Nat) (arr : Nat → BitVec 32)
    (hpc : s.pc = base + Stage1Labels.process_block) (hrun : s.status = .Running)
    (h0 : ∀ i : Fin 16, lane8 (s.readVReg128 0#5) i = (blockBytes input n ⟨i.val, by omega⟩).toBitVec)
    (h1 : ∀ i : Fin 16, lane8 (s.readVReg128 1#5) i = (blockBytes input n ⟨16 + i.val, by omega⟩).toBitVec)
    (h2 : ∀ i : Fin 16, lane8 (s.readVReg128 2#5) i = (blockBytes input n ⟨32 + i.val, by omega⟩).toBitVec)
    (h3 : ∀ i : Fin 16, lane8 (s.readVReg128 3#5) i = (blockBytes input n ⟨48 + i.val, by omega⟩).toBitVec)
    (hst : LoopState input lut out spv x18v n arr s)
    (hcap : (stage1Blocks input (n + 1)).1.length + 8 ≤ cap) :
    SepWP (stage1WordsProgram base)
      (if (s.readReg64 .x0).ult (s.readReg64 .x1) then base + Stage1Labels.main_loop else base + Stage1Labels.tail_check) s
      (stage1LutMem lut ∗ u32Buf out cap arr ∗ F)
      (fun sf Pf => ∃ arr' : Nat → BitVec 32,
        (Pf ⊢ stage1LutMem lut ∗ u32Buf out cap arr' ∗ F) ∧
        LoopState input lut out spv x18v (n + 1) arr' sf ∧
        sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x1 = s.readReg64 .x1 ∧
        sf.readReg64 .x26 = s.readReg64 .x26) := by
  refine SepWP.seq (utf8_block_spec base lut s _ (blocksList input n) (blockBytes input n)
    hpc hrun h0 h1 h2 h3 hst.consts hst.utf8) ?_
  intro sm Pm hpcm hrunm hmid
  obtain ⟨⟨n0, n1, n2, n3, n4, n5, n6, n7, hutf, hcm, hspU, hgU, hvU⟩, hent⟩ := hmid
  have gU : ∀ r, r ∈ utf8KeptGprs → sm.readReg64 r = s.readReg64 r := hgU
  have vU : ∀ i, i ∈ utf8KeptVregs → sm.readVReg128 i = s.readVReg128 i := hvU
  have e0 : sm.readReg64 .x0 = s.readReg64 .x0 := gU _ (by simp [utf8KeptGprs])
  have e1 : sm.readReg64 .x1 = s.readReg64 .x1 := gU _ (by simp [utf8KeptGprs])
  have hS1 := stage1Blocks_succ_fst input n
  have hS2 := stage1Blocks_succ_snd input n
  have hcap' : (stage1Blocks input n).1.length +
      (bitsOfU64 (stage1BlockStep (blockBytes input n) (stage1Blocks input n).2).1).length + 8
        ≤ cap := by
    rw [hS1, List.length_append, List.length_map] at hcap
    exact hcap
  rw [← e0, ← e1]
  refine SepWP.weaken_pre hent ?_
  refine SepWP.mono (stage1_block_body_spec base lut out sm F (blockBytes input n)
    (stage1Blocks input n).2 (64 * n) (stage1Blocks input n).1.length cap arr hpcm hrunm
    ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ hcm
    ((gU _ (by simp [utf8KeptGprs])).trans hst.escaped)
    ((gU _ (by simp [utf8KeptGprs])).trans hst.inString)
    ((gU _ (by simp [utf8KeptGprs])).trans hst.prevWasScalar)
    ((gU _ (by simp [utf8KeptGprs])).trans hst.x2) hcap'
    ((vU 14#5 (by decide)).trans hst.v14) ((vU 15#5 (by decide)).trans hst.v15)) ?_
  intro sf Pf _ _ hfin
  obtain ⟨arr', hentf, hbp⟩ := hfin
  refine ⟨arr', hentf, ?_, hbp.x0, hbp.x1,
    hbp.x26.trans (gU _ (by simp [utf8KeptGprs]))⟩
  exact
    { consts := hbp.consts
      sp := hbp.sp.trans (hspU.trans hst.sp)
      x18 := hbp.x18.trans ((gU _ (by simp [utf8KeptGprs])).trans hst.x18)
      x19 := hbp.x19.trans ((gU _ (by simp [utf8KeptGprs])).trans hst.x19)
      escaped := by rw [hS2]; exact hbp.escaped
      inString := by rw [hS2]; exact hbp.inString
      prevWasScalar := by rw [hS2]; exact hbp.prevWasScalar
      x2 := by
        rw [hS1, hbp.x2, List.length_append, List.length_map]
      written := by
        rw [hS1]
        exact written_step _ _ _ arr arr' hst.written hbp.keep hbp.emitted
      v14 := by rw [hbp.v14, Nat.mul_succ]
      v15 := by rw [hbp.v15, show 64 * (n + 1) + 32 = 64 * n + 96 by omega]
      utf8 := by
        rw [hbp.v12, hbp.v13, hbp.x24]
        exact hutf }

/-! ## B. A full block from the loop head -/

/-- Carve the `m` bytes at offset `k` out of a byte array (and put them back). -/
theorem bytesAt_split (buf : BitVec 64) (l : List (BitVec 8)) (k m : Nat)
    (h : k + m ≤ l.length) :
    bytesAt buf l =
      (bytesAt (buf + BitVec.ofNat 64 k) ((l.drop k).take m) ∗
        (bytesAt buf (l.take k) ∗ bytesAt (buf + BitVec.ofNat 64 (k + m)) (l.drop (k + m)))) := by
  have e : l = l.take k ++ ((l.drop k).take m ++ l.drop (k + m)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hk : (l.take k).length = k := List.length_take_of_le (by omega)
  have hm : ((l.drop k).take m).length = m :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  conv => lhs; rw [e]
  unfold bytesAt
  rw [pointsToBytes_append, hk, pointsToBytes_append_off buf k (k + m) _ _ (by rw [hm])]
  ac_rfl

/-- **One full block** (`.Lmain_loop` → `.Lmain_loop` / `.Ltail_check`): load block `n` of the input and
    process it; the loop invariant advances from `n` to `n + 1` and `x0` by 64. -/
theorem stage1_full_iter_spec (base lut out spv x18v buf : BitVec 64) (s : State) (F : SepProp)
    (input : ByteArray) (n cap : Nat) (arr : Nat → BitVec 32)
    (hpc : s.pc = base + Stage1Labels.main_loop) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * n))
    (hfull : 64 * (n + 1) ≤ input.size)
    (hst : LoopState input lut out spv x18v n arr s)
    (hcap : (stage1Blocks input (n + 1)).1.length + 8 ≤ cap) :
    SepWP (stage1WordsProgram base)
      (if (buf + BitVec.ofNat 64 (64 * (n + 1))).ult (s.readReg64 .x1)
        then base + Stage1Labels.main_loop else base + Stage1Labels.tail_check) s
      (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ F)
      (fun sf Pf => ∃ arr' : Nat → BitVec 32,
        (Pf ⊢ bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr' ∗ F) ∧
        LoopState input lut out spv x18v (n + 1) arr' sf ∧
        sf.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * (n + 1)) ∧
        sf.readReg64 .x1 = s.readReg64 .x1 ∧
        sf.readReg64 .x26 = s.readReg64 .x26) := by
  have hlen := fullBlock_length input n hfull
  have hsplit := bytesAt_split buf (inputBytes input) (64 * n) 64
    (by rw [inputBytes_length]; omega)
  generalize hQ : (bytesAt buf ((inputBytes input).take (64 * n)) ∗
    bytesAt (buf + BitVec.ofNat 64 (64 * n + 64)) ((inputBytes input).drop (64 * n + 64))) = Q
    at hsplit
  change bytesAt buf (inputBytes input) =
    (bytesAt (buf + BitVec.ofNat 64 (64 * n)) (fullBlock input n) ∗ Q) at hsplit
  have hpre : (bytesAt buf (inputBytes input) ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ F) =
      (bytesAt (buf + BitVec.ofNat 64 (64 * n)) (fullBlock input n) ∗
        (Q ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ F)) := by
    rw [hsplit]; ac_rfl
  rw [hpre]
  refine SepWP.seq (stage1_load_block_spec base s _ _ (fullBlock input n) hlen hpc hrun hx0) ?_
  intro sm Pm hpcm hrunm hmid
  obtain ⟨⟨m0, l0, l1, l2, l3, hspL, _, hgL, hvL⟩, hent⟩ := hmid
  have gL : ∀ r, r ∈ loadGprs → sm.readReg64 r = s.readReg64 r := hgL
  have vL : ∀ i, i ∈ loadVregs → sm.readVReg128 i = s.readVReg128 i := hvL
  have hstm : LoopState input lut out spv x18v n arr sm :=
    loopState_transfer hst hspL
      (fun r hr => gL r (by revert r; simp [tailKeptGprs, loadGprs]))
      (fun i hi => vL i (by revert i; decide))
  have e1 : sm.readReg64 .x1 = s.readReg64 .x1 := gL _ (by simp [loadGprs])
  have e26 : sm.readReg64 .x26 = s.readReg64 .x26 := gL _ (by simp [loadGprs])
  have ex0 : sm.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * (n + 1)) := by
    rw [m0, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]
  have hA := stage1_process_block_spec base lut out spv x18v sm
    (F ∗ bytesAt (buf + BitVec.ofNat 64 (64 * n)) (fullBlock input n) ∗ Q) input n cap arr
    hpcm hrunm
    (fun i => (l0 i).trans (fullBlock_getElem input n hfull _ _))
    (fun i => (l1 i).trans (fullBlock_getElem input n hfull _ _))
    (fun i => (l2 i).trans (fullBlock_getElem input n hfull _ _))
    (fun i => (l3 i).trans (fullBlock_getElem input n hfull _ _)) hstm hcap
  rw [ex0, e1] at hA
  refine SepWP.weaken_pre (Entails.trans hent (Entails.of_eq_explicit ?_)) (SepWP.mono hA ?_)
  · ac_rfl
  intro sf Pf _ _ hfin
  obtain ⟨arr', hentf, hstf, f0, f1, f26⟩ := hfin
  refine ⟨arr', Entails.trans hentf (Entails.of_eq_explicit ?_), hstf, f0, f1,
    f26.trans e26⟩
  rw [hsplit]; ac_rfl

/-! ## C. The space-padded tail block -/

/-- **The tail block** (`.Ltail_check` → `.Ltail_check`): with `1 ≤ rem ≤ 63` bytes left,
    `.Ltail_check` copies them into the scratch block at `sp`, pads with spaces, and one more
    pass through `.Lprocess_block` advances the loop invariant to `n + 1` with `x26 = 0`. -/
theorem stage1_tail_iter_spec (base lut out spv x18v buf : BitVec 64) (s : State) (F : SepProp)
    (input : ByteArray) (n cap rem : Nat) (arr : Nat → BitVec 32) (scratch : List (BitVec 8))
    (hpc : s.pc = base + Stage1Labels.tail_check) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = buf + BitVec.ofNat 64 (64 * n))
    (hrem : rem = input.size - 64 * n) (hn : 64 * n ≤ input.size)
    (hrem1 : 1 ≤ rem) (hrem63 : rem ≤ 63)
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 rem)
    (hst : LoopState input lut out spv x18v n arr s)
    (halign : spv &&& 0xf#64 = 0#64) (hscr : scratch.length = 64)
    (hcap : (stage1Blocks input (n + 1)).1.length + 8 ≤ cap) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.tail_check) s
      (bytesAt buf (inputBytes input) ∗ bytesAt spv scratch ∗ stage1LutMem lut ∗
        u32Buf out cap arr ∗ F)
      (fun sf Pf => ∃ (arr' : Nat → BitVec 32) (scratch' : List (BitVec 8)),
        scratch'.length = 64 ∧
        (Pf ⊢ bytesAt buf (inputBytes input) ∗ bytesAt spv scratch' ∗ stage1LutMem lut ∗
          u32Buf out cap arr' ∗ F) ∧
        LoopState input lut out spv x18v (n + 1) arr' sf ∧
        sf.readReg64 .x26 = 0#64) := by
  have htl : (tailBytes input n).length = rem := by rw [tailBytes_length, hrem]
  have hpl : (padBlock (tailBytes input n)).length = 64 := padBlock_length _ (by omega)
  have hlt : input.size < 64 * (n + 1) := by omega
  have hsplit : bytesAt buf (inputBytes input) =
      (bytesAt buf ((inputBytes input).take (64 * n)) ∗
        bytesAt (buf + BitVec.ofNat 64 (64 * n)) (tailBytes input n)) := by
    have e : inputBytes input = (inputBytes input).take (64 * n) ++ tailBytes input n := by
      rw [tailBytes, List.take_append_drop]
    conv => lhs; rw [e]
    unfold bytesAt
    rw [pointsToBytes_append, List.length_take_of_le (by rw [inputBytes_length]; exact hn)]
  generalize bytesAt buf ((inputBytes input).take (64 * n)) = Q at hsplit
  have hT := SepWP.frame_sepPost
    (F := Q ∗ stage1LutMem lut ∗ u32Buf out cap arr ∗ F)
    (stage1_tail_check_tail_spec base s (buf + BitVec.ofNat 64 (64 * n)) spv rem
      (tailBytes input n) scratch hrem1 hrem63 htl hscr hpc hrun hx0 hx26 hst.sp halign)
  refine SepWP.weaken_pre (Entails.of_eq_explicit ?_) (SepWP.seq hT ?_)
  · rw [hsplit]; ac_rfl
  intro sm Pm hpcm hrunm hmid
  obtain ⟨⟨c0, c1, c2, c3, m26, m1, _, hspT, hgT, hvT⟩, hent⟩ := hmid
  have hstm : LoopState input lut out spv x18v n arr sm := loopState_transfer hst hspT hgT hvT
  have key : ∀ (c : Nat) (_ : c < 4) (i : Fin 16) (j : Nat) (hj : j < 64), j = 16 * c + i.val →
      lane8 (blockChunk (padBlock (tailBytes input n)) c) i =
        (blockBytes input n ⟨j, hj⟩).toBitVec := by
    intro c hc i j hj e
    subst e
    rw [lane8_blockChunk _ hpl c hc]
    exact padBlock_tail_getElem input n hn hlt _ hj
  have hA := stage1_process_block_spec base lut out spv x18v sm
    (F ∗ Q ∗ bytesAt (buf + BitVec.ofNat 64 (64 * n)) (tailBytes input n) ∗
      bytesAt spv (padBlock (tailBytes input n))) input n cap arr hpcm hrunm
    (fun i => by rw [c0]; exact key 0 (by omega) i _ _ (by omega))
    (fun i => by rw [c1]; exact key 1 (by omega) i _ _ (by omega))
    (fun i => by rw [c2]; exact key 2 (by omega) i _ _ (by omega))
    (fun i => by rw [c3]; exact key 3 (by omega) i _ _ (by omega)) hstm hcap
  have hnlt : (sm.readReg64 .x0).ult (sm.readReg64 .x1) = false := by
    rw [m1]; simp [BitVec.ult]
  rw [hnlt] at hA
  simp only [Bool.false_eq_true, ↓reduceIte] at hA
  refine SepWP.weaken_pre (Entails.trans hent (Entails.of_eq_explicit ?_)) (SepWP.mono hA ?_)
  · ac_rfl
  intro sf Pf _ _ hfin
  obtain ⟨arr', hentf, hstf, _, _, f26⟩ := hfin
  refine ⟨arr', padBlock (tailBytes input n), hpl,
    Entails.trans hentf (Entails.of_eq_explicit ?_), hstf, f26.trans m26⟩
  rw [hsplit]; ac_rfl

end SimdJson.Proofs.IterAsm
