import SimdJson.Proofs.StrInline.Steps

/-!
# Stage 2 strings, inline copy: memory accesses

The 16-byte loads of the inline copy (input bytes, possibly running into the padding; the
`0x00 … 0x20 …` mask at `[fp + 368, fp + 432)`), and its stores into the string buffer and the
tape, as `SepLoad64` / `SepStore*` facts about `LiveMemory`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S inputOf byte)
open SimdJson.Proofs.Stage1Bridge (inputBytes)

/-- The input followed by its padding, as the kernel reads it. -/
abbrev inPad (c : Call) : List (BitVec 8) := inputBytes c.input ++ c.padding

/-- The 64 bytes at `[fp + 368, fp + 432)`. -/
abbrev maskBytes : List (BitVec 8) := List.replicate 32 0x00#8 ++ List.replicate 32 0x20#8

theorem inPad_getD (c : Call) (i : Nat) (hi : i < c.input.size) :
    (inPad c).getD i 0#8 = (byte (inputOf c.input) i).toBitVec := by
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  simp [inputBytes, byte, inputOf, hi]

theorem maskBytes_getD (j : Nat) (hj : j < 64) :
    maskBytes.getD j 0#8 = if j < 32 then 0x00#8 else 0x20#8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rename_i h
    simp only [List.length_replicate] at h
    rw [List.getElem?_replicate, if_pos h, if_pos h]; rfl
  · rename_i h
    simp only [List.length_replicate] at h
    rw [List.length_replicate, List.getElem?_replicate, if_pos (by omega), if_neg h]; rfl

/-- Eight input (or padding) bytes. -/
theorem load_input64_str (base : BitVec 64) (c : Call) (entry : State) (d : Data) (o : Nat)
    (hwf : c.WellFormed) (ho : o + 8 ≤ c.input.size + 64) :
    SepLoad64 (c.buf + BitVec.ofNat 64 o) (LiveMemory base c entry d)
      (ByteSlice.readLE (inPad c) o 8) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad64.left (SepLoad64.left ?_)
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  have hp := hwf.padding_length
  have h := SepLoad64.of_pointsToBytes_readLE_RO (a := c.buf + BitVec.ofNat 64 o)
    (P := (c.buf ↦ᵣ inPad c) ∗ emp) (F := emp) (off := o) rfl (by simp; omega) rfl
  rw [sepConj_emp] at h
  exact h

/-- Eight bytes of the mask at `[fp + 368, fp + 432)`. -/
theorem load_mask64 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (o : Nat)
    (ho : o + 8 ≤ 64) :
    SepLoad64 (entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 o) (LiveMemory base c entry d)
      (ByteSlice.readLE maskBytes o 8) := by
  unfold LiveMemory FrameMemory
  refine SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right
    (SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right (SepLoad64.right
    (SepLoad64.right (SepLoad64.right ?_))))))))))
  have h := SepLoad64.of_pointsToBytes_readLE (a := entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 o)
    (P := ((entry.sp - 432#64 + 368#64) ↦ₛ maskBytes) ∗ emp) (F := emp) (off := o) rfl
    (by simp; omega) rfl
  rw [sepConj_emp] at h
  exact h

/-! ## Stores into the string buffer -/

theorem live_str_store32 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off : Nat)
    (a : BitVec 64) (v : BitVec 32) (hoff : off + 4 ≤ d.str.length)
    (ha : c.strbuf + BitVec.ofNat 64 off = a) :
    SepStore32 a v (LiveMemory base c entry d)
      (LiveMemory base c entry { d with str := ByteSlice.write32 d.str off v }) := by
  unfold LiveMemory
  exact SepStore32.right (SepStore32.right (SepStore32.right (SepStore32.left
    (SepStore32.of_pointsToBytes_here a c.strbuf d.str off v hoff ha))))

theorem live_str_store64 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off : Nat)
    (a : BitVec 64) (v : BitVec 64) (hoff : off + 8 ≤ d.str.length)
    (ha : c.strbuf + BitVec.ofNat 64 off = a) :
    SepStore64 a v (LiveMemory base c entry d)
      (LiveMemory base c entry { d with str := ByteSlice.write64 d.str off v }) := by
  unfold LiveMemory
  exact SepStore64.right (SepStore64.right (SepStore64.right (SepStore64.left
    (SepStore64.of_pointsToBytes_here a c.strbuf d.str off v hoff ha))))

theorem live_str_store8 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off : Nat)
    (a : BitVec 64) (v : BitVec 8) (hoff : off + 1 ≤ d.str.length)
    (ha : c.strbuf + BitVec.ofNat 64 off = a) :
    SepStore8 a v (LiveMemory base c entry d)
      (LiveMemory base c entry { d with str := ByteSlice.write8 d.str off v }) := by
  unfold LiveMemory
  exact SepStore8.right (SepStore8.right (SepStore8.right (SepStore8.left
    (SepStore8.of_pointsToBytes_here a c.strbuf d.str off v hoff ha))))

/-- Tape cell `m`. -/
theorem live_tape_store64 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (m : Nat)
    (hm : m < c.tapeCap) (w : BitVec 64) :
    SepStore64 (c.tape + BitVec.ofNat 64 (8 * m)) w (LiveMemory base c entry d)
      (LiveMemory base c entry { d with tape := SimdJson.Proofs.Stage1Loop.u64Set d.tape m w }) := by
  rw [live_tape1_split base c entry d m hm, ← live_tape1_join base c entry d m hm w]
  exact SepStore64.left (SepStore64.here rfl)

/-- `str xt, [xn], #8`. -/
theorem step_str64_post8 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt rn : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.str .X64 (.gpr rt) (.PostIndex (.gpr rn) 8#64)))
    (hrn : s.readReg64 (.gpr rn) = a) (hv : s.readReg64 (.gpr rt) = v)
    (hstore : SepStore64 a v P P') (hk : k + 4#64 = k')
    (hnext : ∀ m' : Memory, SepWP prog target_pc
      (((s.writeReg64 (.gpr rn) (a + 8#64)).setPC (base + k')).setMem m') P' post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_str64 (ea := a) (wb := some (.gpr rn, a + 8#64)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hv hstore ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

theorem extractLsb'_append_lo (a b : BitVec 64) : (a ++ b).extractLsb' 0 64 = b := by
  ext i hi; simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hi]

theorem extractLsb'_append_hi (a b : BitVec 64) : (a ++ b).extractLsb' 64 64 = a := by
  ext i hi; simp [BitVec.getElem_extractLsb', BitVec.getLsbD_append, hi]

end SimdJson.Stage2
