import SimdJson.Proofs.NumMant.ConvertHi

/-!
# Number mantissa: the buffer as `rd`, loads, and step lemmas for the integer paths
-/

namespace SimdJson.Stage2.NumMant

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input inputOf byte bufByte)

/-- **The buffer the number code reads**: the input followed by its 64 padding bytes
    (`bufByte` with the padding of `ReadOnlyMemory`), and `0` beyond. -/
def numRd (c : Call) : Nat → UInt8 :=
  bufByte (inputOf c.input) (c.padding.map UInt8.ofBitVec)

theorem padByte_eq (c : Call) (i : Nat) : padByte c i = (numRd c i).toBitVec := by
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  have hs : (inputOf c.input).bytes.size = c.input.size := rfl
  by_cases hi : i < c.input.size
  · rw [padByte_lt c hi]
    unfold numRd bufByte
    rw [if_pos (by rw [hs]; exact hi)]
  · unfold padByte numRd bufByte
    rw [if_neg (by rw [hs]; exact hi), hs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases c.padding[i - c.input.size]? <;> rfl

theorem numRd_lt (c : Call) {i : Nat} (hi : i < c.input.size) :
    numRd c i = byte (inputOf c.input) i := by
  have := padByte_eq c i
  rw [padByte_lt c hi] at this
  exact (UInt8.toBitVec_inj.mp this).symm

/-- One byte at `buf + p` (input and padding), `p < len + 64`. -/
theorem load_pad8 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (p : Nat)
    (hwf : c.WellFormed) (hp : p < c.input.size + 64) :
    SepLoad8 (c.buf + BitVec.ofNat 64 p) (LiveMemory base c entry d) (numRd c p).toBitVec := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad8.left (SepLoad8.left ?_)
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  have hpad := hwf.padding_length
  have h := SepLoad8.of_pointsToBytesRO (a := c.buf + BitVec.ofNat 64 p)
    (P := (c.buf ↦ᵣ (SimdJson.Proofs.Stage1Bridge.inputBytes c.input ++ c.padding)) ∗ emp)
    (F := emp) (off := p) rfl (by simp; omega) rfl
  rw [sepConj_emp] at h
  rw [← padByte_eq]
  exact h

/-- The 8 bytes at `buf + p` as `numRd`. -/
theorem load_rd64 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (p : Nat)
    (hwf : c.WellFormed) (hp : p + 8 ≤ c.input.size + 64) :
    SepLoad64 (c.buf + BitVec.ofNat 64 p) (LiveMemory base c entry d)
      (pack64 (numRd c p).toBitVec (numRd c (p + 1)).toBitVec (numRd c (p + 2)).toBitVec
        (numRd c (p + 3)).toBitVec (numRd c (p + 4)).toBitVec (numRd c (p + 5)).toBitVec
        (numRd c (p + 6)).toBitVec (numRd c (p + 7)).toBitVec) := by
  have h := load_input64 base c entry d p hwf hp
  simp only [padByte_eq] at h
  exact h

/-- `ldrb wt, [xn, #imm]`. -/
theorem step_ldrb_off {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 8}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad8 (a + imm) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) (v.zeroExtend 64)).setPC (base + k'))
      P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr8 (ea := a + imm) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

/-- `ldr qt, [xn, #imm]`. -/
theorem step_ldrq_off {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {vt rn : BitVec 5} {v1 v2 : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.ldrSimd .Q128 vt (.Offset (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload1 : SepLoad64 (a + imm) P v1)
    (hload2 : SepLoad64 (a + imm + 8#64) P v2) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 vt (v2 ++ v1)).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldrSimd128 (ea := a + imm) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) rfl hload1 hload2 ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

end SimdJson.Stage2.NumMant
