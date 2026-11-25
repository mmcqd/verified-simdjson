import SimdJson.Proofs.Fb.Frame
import SimdJson.Proofs.NumRoutines.ElTable

/-!
# Exact fallback: the rest of memory while the routine runs

`LiveMemory d = (fp - 2048 ↦ₛ d.low) ∗ fbOuter d`; loads of input bytes and table words from
`fbOuter`; the tape cells for the two stores; `Inv` does not see `low` beyond its length.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte pushNumber)
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)
open SimdJson.Proofs.FlattenAsm (u32Buf)
open SimdJson.Format.Stage2Tables (byteAt wordByte tableBytes)

/-- `FrameMemory` without `low`. -/
def fbFrameRest (base : BitVec 64) (entry : State) (d : Data) : SepProp :=
  let fp := entry.sp - 432#64
  u64Buf fp 9 (fun cls => base + arrHandler cls) ∗
  ((fp + 72#64) ↦ₛ d.gapA) ∗
  u64Buf (fp + 128#64) 9 (fun cls => base + objHandler cls) ∗
  ((fp + 200#64) ↦ₛ d.gapB) ∗
  u64Buf (fp + 256#64) 12 (savedReg entry) ∗
  u64Buf (fp + 352#64) 2 d.spill ∗
  ((fp + 368#64) ↦ₛ (List.replicate 32 0x00#8 ++ List.replicate 32 0x20#8))

/-- `LiveMemory` without `low`. -/
def fbOuter (base : BitVec 64) (c : Call) (entry : State) (d : Data) : SepProp :=
  ReadOnlyMemory c ∗ u32Buf c.idx (c.indices.size + 8) (idxFinal c) ∗
  u64Buf c.tape c.tapeCap d.tape ∗ (c.strbuf ↦ₛ d.str) ∗ fbFrameRest base entry d

/-- `fbOuter` without the two tape cells `i`, `j`. -/
def fbOuter2 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (i j : Nat) : SepProp :=
  TwoRestIJ c.tape c.tapeCap i j d.tape ∗ ReadOnlyMemory c ∗
    u32Buf c.idx (c.indices.size + 8) (idxFinal c) ∗ (c.strbuf ↦ₛ d.str) ∗ fbFrameRest base entry d

theorem fb_live_split (base : BitVec 64) (c : Call) (entry : State) (d : Data) :
    LiveMemory base c entry d =
      ((entry.sp - 432#64 - 2048#64) ↦ₛ d.low) ∗ fbOuter base c entry d := by
  simp only [LiveMemory, FrameMemory, fbOuter, fbFrameRest]
  ac_rfl

theorem fb_outer_split (base : BitVec 64) (c : Call) (entry : State) (d : Data) (i j : Nat)
    (hij : i < j) (hj : j < c.tapeCap) :
    fbOuter base c entry d =
      ((c.tape + BitVec.ofNat 64 (8 * i)) ↦₆₄ d.tape i) ∗
        ((c.tape + BitVec.ofNat 64 (8 * j)) ↦₆₄ d.tape j) ∗ fbOuter2 base c entry d i j := by
  unfold fbOuter fbOuter2
  rw [u64Buf_focus2 c.tape c.tapeCap i j d.tape hij hj]
  ac_rfl

/-- After the two stores, with the new frame bytes `L`: `LiveMemory` of the new data. -/
theorem fb_join (base : BitVec 64) (c : Call) (entry : State) (d : Data) (i j : Nat)
    (hij : i < j) (hj : j < c.tapeCap) (L : List (BitVec 8)) (w1 w2 : BitVec 64) :
    ((c.tape + BitVec.ofNat 64 (8 * i)) ↦₆₄ w1) ∗
        ((c.tape + BitVec.ofNat 64 (8 * j)) ↦₆₄ w2) ∗
        (((entry.sp - 432#64 - 2048#64) ↦ₛ L) ∗ fbOuter2 base c entry d i j) =
      LiveMemory base c entry { d with low := L, tape := u64Set (u64Set d.tape i w1) j w2 } := by
  simp only [LiveMemory, FrameMemory, fbOuter2, fbFrameRest]
  rw [← u64Buf_unfocus2 c.tape c.tapeCap i j d.tape w1 w2 hij hj]
  ac_rfl

/-- `Inv` sees `low` only through its length. -/
theorem fb_inv_low {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S} {d : Data}
    {s : State} (hinv : InvExceptPC base c entry cont σ d s) (L : List (BitVec 8))
    (hL : L.length = 2048) : InvExceptPC base c entry cont σ { d with low := L } s :=
  { hinv with sized := ⟨hinv.sized.str, hL, hinv.sized.gapA, hinv.sized.gapB⟩ }

/-- Input byte `p < len`, from `fbOuter`. -/
theorem fb_load_input (base : BitVec 64) (c : Call) (entry : State) (d : Data) (p : Nat)
    (hp : p < c.input.size) :
    SepLoad8 (c.buf + BitVec.ofNat 64 p) (fbOuter base c entry d)
      (byte (inputOf c.input) p).toBitVec := by
  unfold fbOuter ReadOnlyMemory
  refine SepLoad8.left (SepLoad8.left ?_)
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  have h := SepLoad8.of_pointsToBytesRO (a := c.buf + BitVec.ofNat 64 p)
    (P := (c.buf ↦ᵣ (SimdJson.Proofs.Stage1Bridge.inputBytes c.input ++ c.padding)) ∗ emp) (F := emp)
    (off := p) rfl (by simp; omega) rfl
  rw [sepConj_emp] at h
  have hv : (SimdJson.Proofs.Stage1Bridge.inputBytes c.input ++ c.padding).getD p 0#8 =
      (byte (inputOf c.input) p).toBitVec := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    simp [SimdJson.Proofs.Stage1Bridge.inputBytes, byte, inputOf, hp]
  rw [hv] at h
  exact h

/-- A table word, from `fbOuter`. -/
theorem fb_load_table_word (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off w : Nat)
    (hoff : off + 8 ≤ Stage2Tables.size)
    (hb : ∀ k, k < 8 → byteAt (off + k) = wordByte w k) :
    SepLoad64 (c.tables + BitVec.ofNat 64 off) (fbOuter base c entry d) (BitVec.ofNat 64 w) := by
  unfold fbOuter ReadOnlyMemory
  refine SepLoad64.left (SepLoad64.right (SepLoad64.right (SepLoad64.right ?_)))
  have h := SepLoad64.of_pointsToBytesRO (a := c.tables + BitVec.ofNat 64 off)
    (P := (c.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec) ∗ emp) (F := emp)
    (off := off) rfl (by simp [Stage2Tables.tableBytes]; omega) rfl
  rw [sepConj_emp] at h
  rw [tableBytes_getD _ (by omega), tableBytes_getD _ (by omega), tableBytes_getD _ (by omega),
    tableBytes_getD _ (by omega), tableBytes_getD _ (by omega), tableBytes_getD _ (by omega),
    tableBytes_getD _ (by omega), tableBytes_getD _ (by omega)] at h
  have e0 := hb 0 (by omega)
  rw [Nat.add_zero] at e0
  rw [e0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega),
    hb 6 (by omega), hb 7 (by omega), wordByte_bv _ 0 (by omega), wordByte_bv _ 1 (by omega),
    wordByte_bv _ 2 (by omega), wordByte_bv _ 3 (by omega), wordByte_bv _ 4 (by omega),
    wordByte_bv _ 5 (by omega), wordByte_bv _ 6 (by omega), wordByte_bv _ 7 (by omega)] at h
  rw [pack64_extract] at h
  exact h

theorem fb_byteAt_pow10 (k j : Nat) (hk : k < 20) (hj : j < 8) :
    byteAt (13232 + 8 * k + j) = wordByte (10 ^ k) j := by
  unfold byteAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  have h1 : (13232 + 8 * k + j - 13232) / 8 = k := by omega
  have h2 : (13232 + 8 * k + j - 13232) % 8 = j := by omega
  simp only [h1, h2]

/-- `10^k` (`k ≤ 19`) from the table at `13232 + 8 k`. -/
theorem fb_load_pow10 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (k : Nat)
    (hk : k < 20) :
    SepLoad64 (c.tables + BitVec.ofNat 64 (13232 + 8 * k)) (fbOuter base c entry d)
      (BitVec.ofNat 64 (10 ^ k)) :=
  fb_load_table_word base c entry d _ _ (by simp [Stage2Tables.size]; omega)
    (fun j hj => fb_byteAt_pow10 k j hk hj)

end SimdJson.Stage2
