import SimdJson.Proofs.Start.Mem

/-!
# Stage 2 entry: one memory shape for the whole prologue

`st_M` is `ReadOnlyMemory ∗ WritableMemory` / `LiveMemory` with the four parts the prologue
writes as parameters (`IDX`, the saved registers, `TAB`, `MASK`); each `st_M_*` lemma pulls the
part one stretch works on (and the region it loads from) to the front.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Buf)
open SimdJson.Proofs.FlattenAsm (u32Buf u32Bytes)
open SimdJson.Proofs.Stage1Bridge (inputBytes)

/-- The four regions of `ReadOnlyMemory`. -/
abbrev st_romBuf (c : Call) : SepProp := c.buf ↦ᵣ (inputBytes c.input ++ c.padding)
abbrev st_romBitmap (c : Call) : SepProp :=
  c.bitmap ↦ᵣ u64Bytes (c.blockCount + 1)
    (fun b => if b < c.blockCount then bsBitmapWord c.input b else c.bitmapPad)
abbrev st_romTables (c : Call) : SepProp := c.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec

/-- The fixed parts of the frame and buffers. -/
def st_Fix (c : Call) (fp : BitVec 64) (d : Data) : SepProp :=
  u64Buf c.tape c.tapeCap d.tape ∗ (c.strbuf ↦ₛ d.str) ∗
  ((fp - 2048#64) ↦ₛ d.low) ∗ ((fp + 72#64) ↦ₛ d.gapA) ∗ ((fp + 200#64) ↦ₛ d.gapB) ∗
  u64Buf (fp + 352#64) 2 d.spill

def st_M (c : Call) (fp : BitVec 64) (d : Data) (IDX : SepProp) (fS : Nat → BitVec 64)
    (TAB MASK : SepProp) : SepProp :=
  ReadOnlyMemory c ∗ IDX ∗ st_Fix c fp d ∗ savedCells fp fS ∗ TAB ∗ MASK

theorem st_rom_ext (c : Call) :
    ReadOnlyMemory c = (c.ext ↦₆₄ᵣ c.bitmap) ∗ ((c.ext + 8#64) ↦₆₄ᵣ firstBsBlockOffset c.input) ∗
      (st_romBitmap c ∗ st_romTables c ∗ st_romBuf c) := by
  unfold ReadOnlyMemory
  have h : u64Bytes 2 (fun i => if i = 0 then c.bitmap else firstBsBlockOffset c.input) =
      unpack64 c.bitmap ++ unpack64 (firstBsBlockOffset c.input) := by
    rw [u64Bytes_succ, u64Bytes_succ]; simp [u64Bytes]
  rw [h, pointsToBytesRO_append c.ext, unpack64_length, ← pointsTo64RO_eq_pointsToBytesRO,
    ← pointsTo64RO_eq_pointsToBytesRO]
  unfold st_romBitmap st_romTables st_romBuf
  ac_rfl

/-- Entry: `ReadOnlyMemory ∗ WritableMemory` with the stack bytes cut into pieces. -/
theorem st_M_entry (c : Call) (sp : BitVec 64) (idxData : Nat → BitVec 32) (d : Data)
    (fA fB fS fM : Nat → BitVec 64)
    (hl : d.low.length = 2048) (hA : d.gapA.length = 56) (hB : d.gapB.length = 56) :
    (ReadOnlyMemory c ∗ WritableMemory c sp idxData d.tape d.str
      (st_stackList d.low fA d.gapA fB d.gapB fS d.spill fM)) =
    st_M c (sp - 432#64) d (u32Buf c.idx (c.indices.size + 8) idxData) fS
      (u64Buf (sp - 432#64) 9 fA ∗ u64Buf (sp - 432#64 + 128#64) 9 fB)
      (u64Buf (sp - 432#64 + 368#64) 8 fM) := by
  unfold WritableMemory
  rw [← st_stack_join sp d.low fA d.gapA fB d.gapB fS d.spill fM hl hA hB]
  unfold st_stackCells st_M st_Fix
  rw [u64Buf_twelve]
  ac_rfl

/-- Exit: `LiveMemory` is the same shape with the prologue's contents. -/
theorem st_M_live (base : BitVec 64) (c : Call) (entry : State) (d : Data) :
    LiveMemory base c entry d =
    st_M c (entry.sp - 432#64) d (u32Buf c.idx (c.indices.size + 8) (idxFinal c)) (savedReg entry)
      (u64Buf (entry.sp - 432#64) 9 (fun cls => base + arrHandler cls) ∗
        u64Buf (entry.sp - 432#64 + 128#64) 9 (fun cls => base + objHandler cls))
      ((entry.sp - 432#64 + 368#64) ↦ₛ (List.replicate 32 0x00#8 ++ List.replicate 32 0x20#8)) := by
  unfold LiveMemory FrameMemory st_M st_Fix
  simp only [u64Buf_twelve]
  ac_rfl

theorem st_M_save (c : Call) (fp : BitVec 64) (d : Data) (IDX : SepProp) (fS : Nat → BitVec 64)
    (TAB MASK : SepProp) :
    st_M c fp d IDX fS TAB MASK =
      savedCells fp fS ∗ (ReadOnlyMemory c ∗ IDX ∗ st_Fix c fp d ∗ TAB ∗ MASK) := by
  unfold st_M; ac_rfl

theorem st_M_idx (c : Call) (fp : BitVec 64) (d : Data) (A B : SepProp) (fS : Nat → BitVec 64)
    (TAB MASK : SepProp) :
    st_M c fp d (A ∗ B) fS TAB MASK =
      B ∗ (A ∗ (ReadOnlyMemory c ∗ st_Fix c fp d ∗ savedCells fp fS ∗ TAB ∗ MASK)) := by
  unfold st_M; ac_rfl

theorem st_M_ext (c : Call) (fp : BitVec 64) (d : Data) (IDX : SepProp) (fS : Nat → BitVec 64)
    (TAB MASK : SepProp) :
    st_M c fp d IDX fS TAB MASK =
      (c.ext ↦₆₄ᵣ c.bitmap) ∗ ((c.ext + 8#64) ↦₆₄ᵣ firstBsBlockOffset c.input) ∗
        (st_romBitmap c ∗ (st_romTables c ∗ st_romBuf c ∗ IDX ∗ st_Fix c fp d ∗ savedCells fp fS ∗
          TAB ∗ MASK)) := by
  unfold st_M; rw [st_rom_ext]; ac_rfl

theorem st_M_mask (c : Call) (fp : BitVec 64) (d : Data) (IDX : SepProp) (fS : Nat → BitVec 64)
    (TAB MASK : SepProp) :
    st_M c fp d IDX fS TAB MASK =
      MASK ∗ (st_romTables c ∗ (c.ext ↦ᵣ u64Bytes 2 (fun i => if i = 0 then c.bitmap
        else firstBsBlockOffset c.input)) ∗ st_romBitmap c ∗ st_romBuf c ∗ IDX ∗ st_Fix c fp d ∗
        savedCells fp fS ∗ TAB) := by
  unfold st_M ReadOnlyMemory st_romBitmap st_romTables st_romBuf; ac_rfl

theorem st_M_tab (c : Call) (fp : BitVec 64) (d : Data) (IDX : SepProp) (fS : Nat → BitVec 64)
    (TAB MASK : SepProp) :
    st_M c fp d IDX fS TAB MASK =
      TAB ∗ (ReadOnlyMemory c ∗ IDX ∗ st_Fix c fp d ∗ savedCells fp fS ∗ MASK) := by
  unfold st_M; ac_rfl

/-! ## Loads from the read-only regions -/

theorem st_readLE_u64Bytes (n : Nat) (f : Nat → BitVec 64) (k : Nat) (hk : k < n) :
    ByteSlice.readLE (u64Bytes n f) (8 * k) 8 = f k := by
  have hg : ∀ i, i < 8 * n → (u64Bytes n f).getD i 0#8 = (f (i / 8)).extractLsb' (8 * (i % 8)) 8 := by
    intro i hi; simp [u64Bytes, List.getD_eq_getElem?_getD, hi]
  rw [← ByteSlice.pack64_eq_readLE_8]
  rw [hg _ (by omega), hg _ (by omega), hg _ (by omega), hg _ (by omega),
    hg _ (by omega), hg _ (by omega), hg _ (by omega), hg _ (by omega)]
  rw [show 8 * k / 8 = k by omega, show (8 * k + 1) / 8 = k by omega,
    show (8 * k + 2) / 8 = k by omega, show (8 * k + 3) / 8 = k by omega,
    show (8 * k + 4) / 8 = k by omega, show (8 * k + 5) / 8 = k by omega,
    show (8 * k + 6) / 8 = k by omega, show (8 * k + 7) / 8 = k by omega,
    show 8 * k % 8 = 0 by omega, show (8 * k + 1) % 8 = 1 by omega,
    show (8 * k + 2) % 8 = 2 by omega, show (8 * k + 3) % 8 = 3 by omega,
    show (8 * k + 4) % 8 = 4 by omega, show (8 * k + 5) % 8 = 5 by omega,
    show (8 * k + 6) % 8 = 6 by omega, show (8 * k + 7) % 8 = 7 by omega]
  generalize f k = w
  simp only [pack64]
  bv_decide

theorem st_load_bitmap (c : Call) (X : SepProp) (k : Nat) (hk : k < c.blockCount) :
    SepLoad64 (c.bitmap + BitVec.ofNat 64 (8 * k)) (st_romBitmap c ∗ X)
      (bsBitmapWord c.input k) := by
  refine SepLoad64.left ?_
  have h := SepLoad64.of_pointsToBytes_readLE_RO (a := c.bitmap + BitVec.ofNat 64 (8 * k))
    (P := st_romBitmap c ∗ emp) (F := emp) (off := 8 * k) rfl (by simp; omega) rfl
  rw [st_readLE_u64Bytes _ _ _ (by omega), sepConj_emp] at h
  simpa [hk] using h

theorem st_load_tables (c : Call) (X : SepProp) (off : Nat) (h : off + 8 ≤ 13392) :
    SepLoad64 (c.tables + BitVec.ofNat 64 off) (st_romTables c ∗ X)
      (ByteSlice.readLE st_tb off 8) := by
  refine SepLoad64.left ?_
  have h := SepLoad64.of_pointsToBytes_readLE_RO (a := c.tables + BitVec.ofNat 64 off)
    (P := st_romTables c ∗ emp) (F := emp) (off := off) rfl (by rw [st_tb_length]; omega) rfl
  rw [sepConj_emp] at h
  exact h

theorem st_load_idx0 (c : Call) (idxData : Nat → BitVec 32) (X : SepProp)
    (hn : 0 < c.indices.size) :
    SepLoad32 c.idx (u32Buf c.idx c.indices.size idxData ∗ X) (idxData 0) := by
  refine SepLoad32.left ?_
  have h := SepLoad32.of_pointsToBytes (a := c.idx)
    (P := u32Buf c.idx c.indices.size idxData ∗ emp) (F := emp) (off := 4 * 0) rfl
    (by simp; omega) (by simp)
  rw [pack32_u32Bytes _ _ _ hn, sepConj_emp] at h
  exact h

end SimdJson.Stage2
