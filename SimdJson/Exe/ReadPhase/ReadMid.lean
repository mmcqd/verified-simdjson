import SimdJson.Exe.ReadPhase.Steps1

/-!
# Read phase: one `read`

From `.Lexe_read` with `len` bytes in a `z`-byte buffer, through the `read` of
`count = z − len − 64` bytes, to the `cmp` after it with `x0 = r`, the number of bytes
delivered: `r = min count (M − len)`, and they are in the buffer after the first `len`.
-/

namespace SimdJson.Exe.ReadPhase

open Arm64 Arm64.Process ProofLib SimdJson.Generated

/-! ## Arithmetic and lists -/

theorem sub3 {z len : Nat} (h : len + 64 < z) (hz : z < 2 ^ 64) :
    BitVec.ofNat 64 z - BitVec.ofNat 64 len - 64#64 = BitVec.ofNat 64 (z - len - 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem toNat_small {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem buf_split_read (l : List (BitVec 8)) (len z : Nat) (hz : len + 64 < z) :
    l.take len ++ List.replicate (z - len) 0#8 =
      l.take len ++ List.replicate (z - len - 64) 0#8 ++ List.replicate 64 0#8 := by
  rw [List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel (by omega)]

theorem take_chunk {α : Type} (dl : List α) (count : Nat) :
    dl.take (dl.take count).length = dl.take count := by
  rcases Nat.le_total count dl.length with h | h
  · rw [List.length_take, Nat.min_eq_left h]
  · rw [List.length_take, Nat.min_eq_right h, List.take_of_length_le h,
      List.take_of_length_le (Nat.le_refl _)]

theorem buf_after (l : List (BitVec 8)) (len count z : Nat) (hz : len + 64 + count = z) :
    l.take (len + ((l.drop len).take count).length) ++
        List.replicate (z - (len + ((l.drop len).take count).length)) 0#8 =
      l.take len ++ ((l.drop len).take count ++
        List.replicate (count - ((l.drop len).take count).length) 0#8) ++
        List.replicate 64 0#8 := by
  have hr : ((l.drop len).take count).length ≤ count := List.length_take_le _ _
  rw [List.take_add, take_chunk,
    show z - (len + ((l.drop len).take count).length) =
      count - ((l.drop len).take count).length + 64 by omega,
    List.replicate_add]
  simp only [List.append_assoc]

/-! ## The block -/

theorem read_mid {inputs : ProcessInputs} {sp0 : BitVec 64} {R : SepProp} {len z : Nat}
    {s : State} (h : AtRead inputs sp0 R len z s) :
    ∃ s2 r, Steps exeProgram s s2 ∧ s2.pc = 0x400040#64 ∧ s2.status = .Running ∧
      s2.readReg64 .x0 = BitVec.ofNat 64 r ∧ s2.readReg64 .x20 = BitVec.ofNat 64 len ∧
      s2.readReg64 .x22 = BitVec.ofNat 64 z ∧ r ≤ z - len - 64 ∧
      len + r ≤ inputs.stdin.length ∧ (r = 0 → len = inputs.stdin.length) ∧
      s2.trace = [] ∧ exeProgram.CodeLoaded s2.mem ∧ (∃ P, s2.mem ⊨ P ∗ R) ∧
      (len + r < 2 ^ 31 → Common inputs sp0 R (len + r) z s2) := by
  have hlo := h.lo
  have hhi := h.hi
  have hlen := h.len_le
  have hlt := h.len_lt
  have hmib : mib = 1048576 := rfl
  obtain ⟨s1, hst1, hpc1, hrun1, Pf1, hm1, hpost1⟩ :=
    run_block (read1_spec s (ExeLabels.imageEnd ↦ₛ buf inputs len z) h.pc h.running)
      h.memory h.code
  obtain ⟨rfl, ⟨hmem1, hfs1, hbrk1, hbs1, hph1, htr1, hsp1⟩, h0, h1, h2, h8, h19, h20, h22⟩ :=
    hpost1
  rw [h.x19, h.x20] at h1
  rw [h.x22, h.x20, sub3 (by omega) (by omega)] at h2
  have hcnt : (BitVec.ofNat 64 (z - len - 64)).toNat = z - len - 64 := toNat_small (by omega)
  have hA : (ExeLabels.imageEnd + BitVec.ofNat 64 len).toNat = 0x40e000 + len :=
    toNat_imageEnd_add (by omega)
  have e1 : (ExeLabels.imageEnd ↦ₛ buf inputs len z) =
      ((ExeLabels.imageEnd + BitVec.ofNat 64 len) ↦ₛ List.replicate (z - len - 64) 0#8) ∗
        ((ExeLabels.imageEnd ↦ₛ inputs.stdin.take len) ∗
          ((ExeLabels.imageEnd + BitVec.ofNat 64 len + BitVec.ofNat 64 (z - len - 64)) ↦ₛ
            List.replicate 64 0#8)) := by
    have := split3 ExeLabels.imageEnd (inputs.stdin.take len)
      (List.replicate (z - len - 64) 0#8) (List.replicate 64 0#8)
    rw [List.length_take, Nat.min_eq_left hlen, List.length_replicate] at this
    rw [← this]
    unfold buf
    rw [buf_split_read _ _ _ hhi]
  rw [e1] at hm1
  have hL1 := hst1.codeLoaded h.code
  obtain ⟨s2, hst2, hpc2, hrun2, Pf2, hm2, hpost2⟩ := run_block
    (readsvc_spec s1 _ (List.replicate (z - len - 64) 0#8) _ _ len hpc1 hrun1 h8 h0 h1 h2
      (by rw [List.length_replicate, hcnt]) (by rw [hfs1]; exact h.fd0) (by omega) (by omega))
    hm1 hL1
  obtain ⟨rfl, hmem2, hfs2, hx0, hbrk2, hbs2, hph2, htr2, hsp2, h19', h20', h22'⟩ := hpost2
  have hst : s1.fs.stdin = inputs.stdin := by rw [hfs1]; exact h.stdin
  rw [hst, hcnt] at hm2 hmem2 hfs2 hx0
  have hr_le : ((inputs.stdin.drop len).take (z - len - 64)).length ≤ z - len - 64 :=
    List.length_take_le _ _
  have hr_eq : ((inputs.stdin.drop len).take (z - len - 64)).length =
      min (z - len - 64) (inputs.stdin.length - len) := by
    rw [List.length_take, List.length_drop]
  refine ⟨s2, ((inputs.stdin.drop len).take (z - len - 64)).length, hst1.trans hst2, hpc2, hrun2,
    hx0, by rw [h20', h20, h.x20], by rw [h22', h22, h.x22], hr_le, by omega,
    fun h0 => by omega, by rw [htr2, htr1, h.trace], (hst1.trans hst2).codeLoaded h.code,
    ⟨_, hm2⟩, fun hlt' => ?_⟩
  have e2 : (ExeLabels.imageEnd ↦ₛ
      buf inputs (len + ((inputs.stdin.drop len).take (z - len - 64)).length) z) =
      ((ExeLabels.imageEnd + BitVec.ofNat 64 len) ↦ₛ
        ((inputs.stdin.drop len).take (z - len - 64) ++
          (List.replicate (z - len - 64) 0#8).drop
            ((inputs.stdin.drop len).take (z - len - 64)).length)) ∗
        ((ExeLabels.imageEnd ↦ₛ inputs.stdin.take len) ∗
          ((ExeLabels.imageEnd + BitVec.ofNat 64 len + BitVec.ofNat 64 (z - len - 64)) ↦ₛ
            List.replicate 64 0#8)) := by
    have := split3 ExeLabels.imageEnd (inputs.stdin.take len)
      ((inputs.stdin.drop len).take (z - len - 64) ++
        (List.replicate (z - len - 64) 0#8).drop
          ((inputs.stdin.drop len).take (z - len - 64)).length) (List.replicate 64 0#8)
    rw [List.length_take (l := inputs.stdin), Nat.min_eq_left hlen, List.length_append,
      List.length_drop, List.length_replicate, Nat.add_sub_cancel' hr_le] at this
    rw [← this, List.drop_replicate]
    unfold buf
    exact congrArg _ (buf_after inputs.stdin len (z - len - 64) z (by omega))
  exact
    { running := hrun2, sp := by rw [hsp2, hsp1, h.sp],
      brkStart := by rw [hbs2, hbs1, h.brkStart], trace := by rw [htr2, htr1, h.trace],
      code := (hst1.trans hst2).codeLoaded h.code,
      stdin := by rw [hfs2]; exact hst, fd0 := by rw [hfs2]; simp [FsState.setFd],
      x19 := by rw [h19', h19, h.x19], x22 := by rw [h22', h22, h.x22],
      brk := by rw [hbrk2, hbrk1, h.brk], physMem := by rw [hph2, hph1]; exact h.physMem,
      memory := by rw [e2]; exact hm2,
      heap := heapFree_of_mem h.heap (fun b => by simp [hmem2, hmem1]),
      len_le := by omega, len_lt := hlt', z_mod := h.z_mod }

end SimdJson.Exe.ReadPhase
