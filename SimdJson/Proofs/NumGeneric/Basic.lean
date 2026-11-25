import SimdJson.Proofs.NumRoutines.GenDecodes
import SimdJson.Proofs.NumRoutines.Push

/-!
# `.Lnum_generic`: shared definitions

* `NgKeeps s t`: `t` differs from `s` only in `x10`, `x12`–`x15`, `x19`–`x23`, `v0`–`v4`, the
  flags and the pc (the routine's body between prologue and epilogue);
* `ng_inv_keep8` / `ng_inv_push8`: `InvExceptPC` through such code (`v4` is written by `fmov d4, x12`,
  so the `v3+` versions of `NumRoutines` do not apply);
* `ng_lowWith`: `Data.low` with the routine's six save slots `[fp - 64, fp - 16)` replaced.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte pushNumber numberWords)
open SimdJson.Proofs.Stage1Loop (u64Set u64Buf)
open SimdJson.Proofs.FlattenAsm (u32Buf)

/-- The registers the routine's body writes. -/
abbrev ng_genWs : List Reg := [.x10, .x12, .x13, .x14, .x15, .x19, .x20, .x21, .x22, .x23]

structure NgKeeps (s t : State) : Prop where
  run : t.status = .Running
  sp : t.sp = s.sp
  regs : ∀ r : Reg, r ∉ ng_genWs → t.readReg64 r = s.readReg64 r
  vregs : ∀ i : BitVec 5, 5 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i

theorem NgKeeps.trans {s t u : State} (h1 : NgKeeps s t) (h2 : NgKeeps t u) : NgKeeps s u :=
  ⟨h2.run, h2.sp.trans h1.sp, fun r hr => (h2.regs r hr).trans (h1.regs r hr),
    fun i hi => (h2.vregs i hi).trans (h1.vregs i hi)⟩

theorem NgKeeps.refl {s : State} (h : s.status = .Running) : NgKeeps s s :=
  ⟨h, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `InvExceptPC` survives code that writes only temporaries and `v0`–`v7`. -/
theorem ng_inv_keep8 {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d s)
    (hrun : t.status = .Running) (hsp : t.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 8 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i) :
    InvExceptPC base c entry cont σ d t := by
  unfold InvExceptPC at *
  have k : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      (t.setPC (ctlPC base (inputOf c.input) cont)).readReg64 r =
        (s.setPC (ctlPC base (inputOf c.input) cont)).readReg64 r := by
    intro r hr; simp only [Arm64.State.readReg64_setPC]; exact hregs r hr
  have kv : ∀ i : BitVec 5, 8 ≤ i.toNat →
      (t.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 i =
        (s.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 i := by
    intro i hi; simp only [State.readVReg128_setPC]; exact hv i hi
  have kv' : ∀ j : Nat, 16 ≤ j → j ≤ 25 →
      (t.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 (BitVec.ofNat 5 j) =
        (s.setPC (ctlPC base (inputOf c.input) cont)).readVReg128 (BitVec.ofNat 5 j) := by
    intro j h1 h2; exact kv _ (by simp; omega)
  exact
    { ok := hinv.ok, sized := hinv.sized, pc := by simp,
      running := by simp [hrun], sp := by simp [hsp]; simpa using hinv.sp,
      x18 := (k .x18 (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (kv i h1).trans (hinv.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hinv.x0, x1 := (k .x1 (by simp)).trans hinv.x1,
      x2 := (k .x2 (by simp)).trans hinv.x2, x3 := (k .x3 (by simp)).trans hinv.x3,
      x4 := (k .x4 (by simp)).trans hinv.x4,
      x5 := (k .x5 (by simp)).trans hinv.x5,
      x6 := (k .x6 (by simp)).trans hinv.x6, x7 := (k .x7 (by simp)).trans hinv.x7,
      x16 := (k .x16 (by simp)).trans hinv.x16,
      x17 := (k .x17 (by simp)).trans hinv.x17, x28 := (k .x28 (by simp)).trans hinv.x28,
      x8 := by rw [k .x8 (by simp)]; exact hinv.x8,
      x29 := (k .x29 (by simp)).trans hinv.x29,
      v25 := by rw [kv' 25 (by omega) (by omega)]; exact hinv.v25,
      x9 := fun p hp => by rcases hcont with h | h | h <;> subst h <;> simp at hp,
      x19 := (k .x19 (by simp)).trans hinv.x19, x20 := (k .x20 (by simp)).trans hinv.x20,
      x21 := (k .x21 (by simp)).trans hinv.x21, x22 := (k .x22 (by simp)).trans hinv.x22,
      x23 := (k .x23 (by simp)).trans hinv.x23, x24 := (k .x24 (by simp)).trans hinv.x24,
      x25 := (k .x25 (by simp)).trans hinv.x25, x26 := (k .x26 (by simp)).trans hinv.x26,
      x27 := (k .x27 (by simp)).trans hinv.x27,
      v16 := (kv' 16 (by omega) (by omega)).trans hinv.v16,
      v17 := (kv' 17 (by omega) (by omega)).trans hinv.v17,
      v18 := (kv' 18 (by omega) (by omega)).trans hinv.v18,
      v19 := (kv' 19 (by omega) (by omega)).trans hinv.v19,
      v20 := (kv' 20 (by omega) (by omega)).trans hinv.v20,
      v21 := (kv' 21 (by omega) (by omega)).trans hinv.v21,
      v22 := (kv' 22 (by omega) (by omega)).trans hinv.v22,
      v23 := (kv' 23 (by omega) (by omega)).trans hinv.v23,
      v24 := (kv' 24 (by omega) (by omega)).trans hinv.v24,
      tape := hinv.tape, str := hinv.str, sp_aligned := hinv.sp_aligned }

/-- `inv_push` for code that may also write `v3`–`v7`. -/
theorem ng_inv_push8 {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s t : State} (dn : DomNumber) (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d s) (hroom : σ.tape.size + 2 ≤ 2 * σ.k + 1)
    (hrun : t.status = .Running) (hsp : t.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x4, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x30] →
      t.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, 8 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i)
    (h4 : t.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 2))) :
    InvExceptPC base c entry cont (pushNumber σ dn)
      (pushData d σ.tape.size (numberWords dn).1.toBitVec (numberWords dn).2.toBitVec) t := by
  -- go through a state that agrees with `s` on `v3`–`v7`
  let t' : State := ((((t.writeVReg128 3#5 (s.readVReg128 3#5)).writeVReg128 4#5
    (s.readVReg128 4#5)).writeVReg128 5#5 (s.readVReg128 5#5)).writeVReg128 6#5
    (s.readVReg128 6#5)).writeVReg128 7#5 (s.readVReg128 7#5)
  have hv' : ∀ i : BitVec 5, 3 ≤ i.toNat → t'.readVReg128 i = s.readVReg128 i := by
    intro i hi
    by_cases h8 : 8 ≤ i.toNat
    · have h3 : i ≠ 3#5 := by intro h; subst h; simp at h8
      have h4 : i ≠ 4#5 := by intro h; subst h; simp at h8
      have h5 : i ≠ 5#5 := by intro h; subst h; simp at h8
      have h6 : i ≠ 6#5 := by intro h; subst h; simp at h8
      have h7 : i ≠ 7#5 := by intro h; subst h; simp at h8
      simp [t', h3, h4, h5, h6, h7, hv i h8]
    · have : i = 3#5 ∨ i = 4#5 ∨ i = 5#5 ∨ i = 6#5 ∨ i = 7#5 := by
        have : i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨ i.toNat = 7 := by omega
        rcases this with h | h | h | h | h
        · exact Or.inl (BitVec.eq_of_toNat_eq h)
        · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
        · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))))
      rcases this with h | h | h | h | h <;> subst h <;> simp [t']
  have h := inv_push dn hcont hinv hroom (t := t') (by simpa [t'] using hrun)
    (by simpa [t'] using hsp) (fun r hr => by simpa [t'] using hregs r hr) hv'
    (by simpa [t'] using h4)
  refine ng_inv_keep8 hcont h hrun (by simp [t']) (fun r _ => by simp [t']) ?_
  intro i h8
  have h3 : i ≠ 3#5 := by intro h; subst h; simp at h8
  have h4 : i ≠ 4#5 := by intro h; subst h; simp at h8
  have h5 : i ≠ 5#5 := by intro h; subst h; simp at h8
  have h6 : i ≠ 6#5 := by intro h; subst h; simp at h8
  have h7 : i ≠ 7#5 := by intro h; subst h; simp at h8
  simp [t', h3, h4, h5, h6, h7]

/-- `InvExceptPC` does not look at `Data.low` beyond its length. -/
theorem ng_inv_low {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s : State} (hinv : InvExceptPC base c entry cont σ d s) (L : List (BitVec 8))
    (hL : L.length = 2048) : InvExceptPC base c entry cont σ { d with low := L } s :=
  { hinv with sized := ⟨hinv.sized.str, hL, hinv.sized.gapA, hinv.sized.gapB⟩ }

/-! ## The six save slots -/

/-- `Data.low` with the words `w0 … w5` at byte offsets `1984 … 2024`. -/
def ng_lowWith (L : List (BitVec 8)) (w0 w1 w2 w3 w4 w5 : BitVec 64) : List (BitVec 8) :=
  L.take 1984 ++ (unpack64 w0 ++ (unpack64 w1 ++ (unpack64 w2 ++ (unpack64 w3 ++
    (unpack64 w4 ++ (unpack64 w5 ++ L.drop 2032))))))

theorem ng_lowWith_length (L : List (BitVec 8)) (hL : L.length = 2048) (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    (ng_lowWith L w0 w1 w2 w3 w4 w5).length = 2048 := by
  simp [ng_lowWith, hL]

theorem ng_lowWith_exists (L : List (BitVec 8)) (hL : L.length = 2048) :
    ∃ w0 w1 w2 w3 w4 w5 : BitVec 64, L = ng_lowWith L w0 w1 w2 w3 w4 w5 := by
  have e8 : ∀ (M : List (BitVec 8)) (n : Nat), 8 + n ≤ M.length → ∃ w, M.take 8 = unpack64 w :=
    fun M n h => exists_unpack64_of_length_8 (by simp; omega)
  obtain ⟨w0, h0⟩ := e8 (L.drop 1984) 56 (by simp; omega)
  obtain ⟨w1, h1⟩ := e8 (L.drop 1992) 48 (by simp; omega)
  obtain ⟨w2, h2⟩ := e8 (L.drop 2000) 40 (by simp; omega)
  obtain ⟨w3, h3⟩ := e8 (L.drop 2008) 32 (by simp; omega)
  obtain ⟨w4, h4⟩ := e8 (L.drop 2016) 24 (by simp; omega)
  obtain ⟨w5, h5⟩ := e8 (L.drop 2024) 16 (by simp; omega)
  refine ⟨w0, w1, w2, w3, w4, w5, ?_⟩
  unfold ng_lowWith
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5]
  rw [show L.drop 2032 = (L.drop 2024).drop 8 by simp [List.drop_drop], List.take_append_drop,
    show L.drop 2024 = (L.drop 2016).drop 8 by simp [List.drop_drop], List.take_append_drop,
    show L.drop 2016 = (L.drop 2008).drop 8 by simp [List.drop_drop], List.take_append_drop,
    show L.drop 2008 = (L.drop 2000).drop 8 by simp [List.drop_drop], List.take_append_drop,
    show L.drop 2000 = (L.drop 1992).drop 8 by simp [List.drop_drop], List.take_append_drop,
    show L.drop 1992 = (L.drop 1984).drop 8 by simp [List.drop_drop], List.take_append_drop,
    List.take_append_drop]

/-- The six save slots at `a = sp` (`fp - 64`). -/
def ng_genCells (a w0 w1 w2 w3 w4 w5 : BitVec 64) : SepProp :=
  (a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3) ∗
    ((a + 32#64) ↦₆₄ w4) ∗ ((a + 40#64) ↦₆₄ w5)

/-- `LiveMemory` without the six save slots. -/
def ng_GenHole (base : BitVec 64) (c : Call) (entry : State) (d : Data) (L : List (BitVec 8)) :
    SepProp :=
  let fp := entry.sp - 432#64
  ReadOnlyMemory c ∗ u32Buf c.idx (c.indices.size + 8) (idxFinal c) ∗
  u64Buf c.tape c.tapeCap d.tape ∗ (c.strbuf ↦ₛ d.str) ∗
  ((fp - 2048#64) ↦ₛ L.take 1984) ∗ ((fp - 16#64) ↦ₛ L.drop 2032) ∗
  u64Buf fp 9 (fun cls => base + arrHandler cls) ∗
  ((fp + 72#64) ↦ₛ d.gapA) ∗
  u64Buf (fp + 128#64) 9 (fun cls => base + objHandler cls) ∗
  ((fp + 200#64) ↦ₛ d.gapB) ∗
  u64Buf (fp + 256#64) 12 (savedReg entry) ∗
  u64Buf (fp + 352#64) 2 d.spill ∗
  ((fp + 368#64) ↦ₛ (List.replicate 32 0x00#8 ++ List.replicate 32 0x20#8))

theorem ng_live_cells (base : BitVec 64) (c : Call) (entry : State) (d : Data) (L : List (BitVec 8))
    (hL : L.length = 2048) (w0 w1 w2 w3 w4 w5 : BitVec 64) :
    LiveMemory base c entry { d with low := ng_lowWith L w0 w1 w2 w3 w4 w5 } =
      ng_genCells (entry.sp - 432#64 - 64#64) w0 w1 w2 w3 w4 w5 ∗ ng_GenHole base c entry d L := by
  unfold LiveMemory FrameMemory ng_GenHole ng_genCells ng_lowWith
  dsimp only
  rw [pointsToBytes_append_len _ (L.take 1984) _ 1984 (by simp; omega),
    pointsToBytes_append_len _ (unpack64 w0) _ 8 rfl,
    pointsToBytes_append_len _ (unpack64 w1) _ 8 rfl,
    pointsToBytes_append_len _ (unpack64 w2) _ 8 rfl,
    pointsToBytes_append_len _ (unpack64 w3) _ 8 rfl,
    pointsToBytes_append_len _ (unpack64 w4) _ 8 rfl,
    pointsToBytes_append_len _ (unpack64 w5) _ 8 rfl]
  simp only [← pointsTo64_eq_pointsToBytes]
  have e0 : entry.sp - 432#64 - 2048#64 + BitVec.ofNat 64 1984 = entry.sp - 432#64 - 64#64 := by
    bv_omega
  rw [e0]
  have e1 : entry.sp - 432#64 - 64#64 + BitVec.ofNat 64 8 = entry.sp - 432#64 - 64#64 + 8#64 := rfl
  have e2 : entry.sp - 432#64 - 64#64 + 8#64 + BitVec.ofNat 64 8 =
      entry.sp - 432#64 - 64#64 + 16#64 := by bv_omega
  have e3 : entry.sp - 432#64 - 64#64 + 16#64 + BitVec.ofNat 64 8 =
      entry.sp - 432#64 - 64#64 + 24#64 := by bv_omega
  have e4 : entry.sp - 432#64 - 64#64 + 24#64 + BitVec.ofNat 64 8 =
      entry.sp - 432#64 - 64#64 + 32#64 := by bv_omega
  have e5 : entry.sp - 432#64 - 64#64 + 32#64 + BitVec.ofNat 64 8 =
      entry.sp - 432#64 - 64#64 + 40#64 := by bv_omega
  have e6 : entry.sp - 432#64 - 64#64 + 40#64 + BitVec.ofNat 64 8 =
      entry.sp - 432#64 - 16#64 := by bv_omega
  rw [e1, e2, e3, e4, e5, e6]
  ac_rfl

end SimdJson.Stage2
