import SimdJson.Proofs.Start.Shape
import SimdJson.Proofs.Start.Save
import SimdJson.Proofs.Start.FailEarly
import SimdJson.Proofs.Start.BsPure
import SimdJson.Proofs.Start.Consts

/-!
# Stage 2 entry: the prologue, assembled

From the function's entry to the first `NEXT` (`0x140`): `st_prologue` chains the six stretches
and hands over a state satisfying `st_AtNext` (everything `Inv` says that does not depend on a
control point, for the model state `initial`) owning `LiveMemory`; with no indices the function
has already returned `-1`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (inputOf firstBackslash)
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Proofs.FlattenAsm (u32Buf)
open SimdJson.Proofs.NeonSteps (splat8)

/-- The machine state at the first `NEXT` (`0x140`). -/
structure st_AtNext (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) : Prop where
  sized : d.WellSized c
  n_pos : 0 < c.indices.size
  pc : s.pc = base + 0x140#64
  running : s.status = .Running
  sp : s.sp = entry.sp - 432#64
  sp_aligned : entry.sp &&& 0xf#64 = 0#64
  x18 : s.readReg64 .x18 = entry.readReg64 .x18
  vregs : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → s.readVReg128 i = entry.readVReg128 i
  x0 : s.readReg64 .x0 = c.buf
  x1 : s.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size
  x2 : s.readReg64 .x2 = c.idx
  x3 : s.readReg64 .x3 = c.idx + BitVec.ofNat 64 (4 * c.indices.size)
  x4 : s.readReg64 .x4 = c.tape + 8#64
  x5 : s.readReg64 .x5 = c.strbuf
  x6 : s.readReg64 .x6 = c.bitmap
  x7 : s.readReg64 .x7 = c.tables
  x16 : s.readReg64 .x16 = c.tape
  x17 : s.readReg64 .x17 = c.tape
  x28 : s.readReg64 .x28 = c.strbuf
  x8 : (firstBackslash (inputOf c.input) 0 < c.input.size ∧
          (s.readReg64 .x8).toNat = firstBackslash (inputOf c.input) 0) ∨
       (firstBackslash (inputOf c.input) 0 = c.input.size ∧ c.input.size ≤ (s.readReg64 .x8).toNat)
  x29 : s.readReg64 .x29 = 0#64
  v25 : s.readVReg128 25#5 = splat8 0xff#8
  x19 : s.readReg64 .x19 = 0x2200000000000000#64
  x20 : s.readReg64 .x20 = 0x6c00000000000000#64
  x21 : s.readReg64 .x21 = 100000000#64
  x22 : s.readReg64 .x22 = 10000000000000000#64
  x23 : s.readReg64 .x23 = 0x00000001000a0064#64
  x24 : s.readReg64 .x24 = entry.sp - 432#64 + 128#64
  x25 : s.readReg64 .x25 = c.tables + 256#64
  x26 : s.readReg64 .x26 = 0x6400000000000000#64
  x27 : s.readReg64 .x27 = c.tables + 1952#64
  v16 : s.readVReg128 16#5 = splat8 0x30#8
  v17 : s.readVReg128 17#5 = splat8 10#8
  v18 : s.readVReg128 18#5 = tableVec 13136
  v19 : s.readVReg128 19#5 = tableVec 13152
  v20 : s.readVReg128 20#5 = tableVec 13168
  v21 : s.readVReg128 21#5 = tableVec 13184
  v22 : s.readVReg128 22#5 = tableVec 13200
  v23 : s.readVReg128 23#5 = tableVec 13216
  v24 : s.readVReg128 24#5 = splat8 0x1f#8

theorem st_stackList_length (low : List (BitVec 8)) (fA : Nat → BitVec 64) (gapA : List (BitVec 8))
    (fB : Nat → BitVec 64) (gapB : List (BitVec 8)) (fS fSp fM : Nat → BitVec 64)
    (hl : low.length = 2048) (hA : gapA.length = 56) (hB : gapB.length = 56) :
    (st_stackList low fA gapA fB gapB fS fSp fM).length = stackBytes := by
  simp [st_stackList, hl, hA, hB]

set_option maxHeartbeats 4000000 in
theorem st_prologue (base : BitVec 64) (c : Call) (entry : State)
    (idxData : Nat → BitVec 32) (tapeData : Nat → BitVec 64) (strData stackData : List (BitVec 8))
    (r : Option (Array UInt64 × Array UInt8))
    (hwf : c.WellFormed) (hent : AtEntry base c entry) (hhold : HoldsIndices idxData c.indices)
    (hstr : strData.length = c.strbufCap) (hstack : stackData.length = stackBytes)
    (hfail : c.indices.size = 0 → r = none)
    (hcont : ∀ (d : Data) (s : State), st_AtNext base c entry d s →
      Run base c entry r s (LiveMemory base c entry d)) :
    Run base c entry r entry
      (ReadOnlyMemory c ∗ WritableMemory c entry.sp idxData tapeData strData stackData) := by
  obtain ⟨low, fA, gapA, fB, gapB, fS, fSp, fM, hl, hA, hB, rfl⟩ := st_stack_exists stackData hstack
  have e1 := st_M_entry c entry.sp idxData ⟨tapeData, strData, low, gapA, gapB, fSp⟩ fA fB fS fM
    hl hA hB
  simp only at e1
  rw [e1]
  unfold Run
  rw [st_M_save]
  refine st_save_spec base entry fS _ hent.pc hent.running hent.sp_aligned ?_
  intro s1 hpc1 hrun1 hsp1 hr1 hv1
  have h3 : s1.readReg64 .x3 = BitVec.ofNat 64 c.indices.size := by
    rw [hr1 _ (by simp)]; exact hent.arg_n
  by_cases hn : c.indices.size = 0
  · rw [hfail hn]
    have e1' := st_M_entry c entry.sp idxData ⟨tapeData, strData, low, gapA, gapB, fSp⟩ fA fB
      (savedReg entry) fM hl hA hB
    simp only at e1'
    refine st_fail_early base c entry s1 _ idxData tapeData strData
      (st_stackList low fA gapA fB gapB (savedReg entry) fSp fM) hpc1 hrun1 hsp1
      hent.sp_aligned (by rw [h3, hn]) (hr1 _ (by simp)) hv1 ?_ hstr
      (st_stackList_length low fA gapA fB gapB _ fSp fM hl hA hB) hhold
    rw [← st_M_save, e1']
  have hn0 : 0 < c.indices.size := by omega
  have hsz := hwf.size_lt_2GiB
  have hnle := indices_size_le c
  have hN : BitVec.ofNat 64 c.indices.size ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  rw [← st_M_save, st_idx_split, st_M_idx]
  refine st_sentinel_spec base s1 c.idx (BitVec.ofNat 64 c.indices.size) (idxData 0) _ _ hpc1 hrun1
    (by rw [hr1 _ (by simp)]; exact hent.arg_idx) h3 hN (st_load_idx0 c idxData _ hn0) ?_
  intro s2 hpc2 hrun2 hsp2 hr2 hv2 h3'
  rw [← st_M_idx, st_idx_final c idxData hhold hn0, st_M_ext]
  have hk : ∀ hB : firstBsBlockOffset c.input ≠ -1#64,
      ((firstBsBlockOffset c.input) >>> 6).toNat < c.blockCount :=
    fun hB => st_bs_block c.input hsz hB
  refine st_bs_spec base s2 c.ext c.bitmap (firstBsBlockOffset c.input)
    (bsBitmapWord c.input ((firstBsBlockOffset c.input) >>> 6).toNat) _ hpc2 hrun2
    (by rw [hr2 _ (by simp), hr1 _ (by simp)]; exact hent.arg_ext) ?_ ?_
  · intro hB
    have hl := st_load_bitmap c (st_romTables c ∗ st_romBuf c ∗
      u32Buf c.idx (c.indices.size + 8) (idxFinal c) ∗
      st_Fix c (entry.sp - 432#64) ⟨tapeData, strData, low, gapA, gapB, fSp⟩ ∗
      savedCells (entry.sp - 432#64) (savedReg entry) ∗
      (u64Buf (entry.sp - 432#64) 9 fA ∗ u64Buf (entry.sp - 432#64 + 128#64) 9 fB) ∗
      u64Buf (entry.sp - 432#64 + 368#64) 8 fM) _ (hk hB)
    have ha : c.bitmap + BitVec.ofNat 64 (8 * ((firstBsBlockOffset c.input) >>> 6).toNat) =
        c.bitmap + ((firstBsBlockOffset c.input) >>> 6) <<< 3 := by
      have := hk hB
      congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
    rw [ha] at hl
    exact hl
  intro s3 hpc3 hrun3 hsp3 hr3 hv3 h1' h6' h8'
  rw [← st_M_ext]
  refine st_consts_spec base s3 _ hpc3 hrun3 ?_
  intro s4 hpc4 hrun4 hsp4 hr4 hv4 h4' h16' h17' h28' h19' h20' h29' h23' h24' h25' h26' h27'
    hv16 hv17 hv24 hv25 hv0 hv1'
  have hsp4' : s4.sp = entry.sp - 432#64 := by rw [hsp4, hsp3, hsp2, hsp1]
  have halign4 : s4.sp &&& 0xf#64 = 0#64 := by
    rw [hsp4']; have := hent.sp_aligned; bv_decide
  have hx7 : s4.readReg64 .x7 = c.tables := by
    rw [hr4 _ (by simp), hr3 _ (by simp), hr2 _ (by simp), hr1 _ (by simp)]; exact hent.arg_tables
  rw [st_M_mask, st_mask_cells]
  refine st_mask_spec base s4 (entry.sp - 432#64) c.tables _ _ _ _ _ hsp4' hpc4 hrun4 halign4 hx7
    (fun off h => st_load_tables c _ off h) ?_
  intro s5 hpc5 hrun5 hsp5 hr5 hv5 h21' h22' hv18 hv19 hv20 hv21 hv22 hv23
  rw [hv0, hv1', st_mask_final, ← st_M_mask, st_M_tab, st_tab_cells]
  refine st_jump_spec base s5 (entry.sp - 432#64) fA fB _ (by rw [hsp5, hsp4']) hpc5 hrun5
    (by rw [hsp5]; exact halign4) ?_
  intro s6 hpc6 hrun6 hsp6 hr6 hv6
  rw [← st_tab_cells, ← st_M_tab, ← st_M_live]
  -- registers through the six stretches
  have g65 : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x21, .x22] → s6.readReg64 r = s4.readReg64 r :=
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [hr6 _ (by simp [hr.1, hr.2.1]), hr5 _ (by simp [hr.2.1, hr.2.2.1, hr.2.2.2])]
  have g31 : ∀ r : Reg, r ≠ .sp → r ∉ [Reg.x1, .x3, .x6, .x8, .x9, .x10] →
      s3.readReg64 r = entry.readReg64 r :=
    fun r hsp hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a1, a3, a6, a8, a9, a10⟩ := hr
      rw [hr3 _ (by simp [a1, a6, a8, a9]), hr2 _ (by simp [a3, a9, a10]), hr1 _ hsp]
  have nm : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
      i ∉ [18#5, 19#5, 20#5, 21#5, 22#5, 23#5] ∧ i ∉ [0#5, 1#5, 16#5, 17#5, 24#5, 25#5] := by
    intro i h1 h2
    constructor
    all_goals
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro h
      rcases h with h | h | h | h | h | h <;> (subst h; simp at h1 h2)
  have hx0 : s2.readReg64 .x0 = c.buf := by
    rw [hr2 .x0 (by simp), hr1 .x0 (by simp)]; exact hent.arg_buf
  have hx1 : s2.readReg64 .x1 = BitVec.ofNat 64 c.input.size := by
    rw [hr2 .x1 (by simp), hr1 .x1 (by simp)]; exact hent.arg_len
  have hx4 : s3.readReg64 .x4 = c.tape := by rw [g31 .x4 (by simp) (by simp)]; exact hent.arg_tape
  have hx5 : s3.readReg64 .x5 = c.strbuf := by
    rw [g31 .x5 (by simp) (by simp)]; exact hent.arg_strbuf
  have hx7' : s3.readReg64 .x7 = c.tables := by
    rw [g31 .x7 (by simp) (by simp)]; exact hent.arg_tables
  have hsp3' : s3.sp = entry.sp - 432#64 := by rw [hsp3, hsp2, hsp1]
  refine hcont _ s6
    { sized := ⟨hstr, hl, hA, hB⟩, n_pos := hn0, pc := hpc6, running := hrun6,
      sp := by rw [hsp6, hsp5, hsp4'],
      sp_aligned := hent.sp_aligned,
      x18 := by rw [g65 .x18 (by simp), hr4 .x18 (by simp), g31 .x18 (by simp) (by simp)],
      vregs := fun i h1 h2 => by
        rw [hv6, hv5 i (nm i h1 h2).1, hv4 i (nm i h1 h2).2, hv3, hv2, hv1],
      x0 := by rw [g65 .x0 (by simp), hr4 .x0 (by simp), g31 .x0 (by simp) (by simp)]; exact hent.arg_buf,
      x1 := by rw [g65 .x1 (by simp), hr4 .x1 (by simp), h1', hx0, hx1],
      x2 := by rw [g65 .x2 (by simp), hr4 .x2 (by simp), g31 .x2 (by simp) (by simp)]; exact hent.arg_idx,
      x3 := by
        rw [g65 .x3 (by simp), hr4 .x3 (by simp), hr3 .x3 (by simp), h3']
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
        omega,
      x4 := by rw [g65 .x4 (by simp), h4', hx4],
      x5 := by rw [g65 .x5 (by simp), hr4 .x5 (by simp), hx5],
      x6 := by rw [g65 .x6 (by simp), hr4 .x6 (by simp), h6'],
      x7 := by rw [g65 .x7 (by simp)]; exact hx7,
      x16 := by rw [g65 .x16 (by simp), h16', hx4],
      x17 := by rw [g65 .x17 (by simp), h17', hx4],
      x28 := by rw [g65 .x28 (by simp), h28', hx5],
      x8 := by
        rw [g65 .x8 (by simp), hr4 .x8 (by simp), h8', hx0, hx1]
        exact st_x8_correct c.input c.buf _ hsz (fun _ => rfl),
      x29 := by rw [g65 .x29 (by simp), h29'],
      v25 := by rw [hv6, hv5 25#5 (by decide)]; exact hv25,
      x19 := by rw [g65 .x19 (by simp), h19'],
      x20 := by rw [g65 .x20 (by simp), h20'],
      x21 := by rw [hr6 .x21 (by simp), h21'],
      x22 := by rw [hr6 .x22 (by simp), h22'],
      x23 := by rw [g65 .x23 (by simp), h23'],
      x24 := by rw [g65 .x24 (by simp), h24', hsp3'],
      x25 := by rw [g65 .x25 (by simp), h25', hx7'],
      x26 := by rw [g65 .x26 (by simp), h26'],
      x27 := by rw [g65 .x27 (by simp), h27', hx7'],
      v16 := by rw [hv6, hv5 16#5 (by decide)]; exact hv16,
      v17 := by rw [hv6, hv5 17#5 (by decide)]; exact hv17,
      v18 := by rw [hv6]; exact hv18,
      v19 := by rw [hv6]; exact hv19,
      v20 := by rw [hv6]; exact hv20,
      v21 := by rw [hv6]; exact hv21,
      v22 := by rw [hv6]; exact hv22,
      v23 := by rw [hv6]; exact hv23,
      v24 := by rw [hv6, hv5 24#5 (by decide)]; exact hv24 }

end SimdJson.Stage2
