import SimdJson.Proofs.Stage2ArrLit

/-!
# Number tails: the loads of the exponent parser

The exponent parser reads the byte after `e`/`E` (`ldrb w10, [x12, #1]!`) and the four bytes
at the first exponent digit (`ldr w12, [x12]`), both possibly in the 64 bytes of padding.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated

/-- Byte `i` of input-and-padding, `i < len + 64`. -/
theorem load_pad8 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (i : Nat)
    (hwf : c.WellFormed) (hi : i < c.input.size + 64) :
    SepLoad8 (c.buf + BitVec.ofNat 64 i) (LiveMemory base c entry d) (padByte c i) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad8.left (SepLoad8.left ?_)
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  have hpad := hwf.padding_length
  have h := SepLoad8.of_pointsToBytesRO (a := c.buf + BitVec.ofNat 64 i)
    (P := (c.buf ↦ᵣ (SimdJson.Proofs.Stage1Bridge.inputBytes c.input ++ c.padding)) ∗ emp)
    (F := emp) (off := i) rfl (by simp; omega) rfl
  rw [sepConj_emp] at h
  exact h

/-- The four bytes at `buf + i` (input and padding), `i + 4 ≤ len + 64`. -/
theorem load_pad32 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (i : Nat)
    (hwf : c.WellFormed) (hi : i + 4 ≤ c.input.size + 64) :
    SepLoad32 (c.buf + BitVec.ofNat 64 i) (LiveMemory base c entry d)
      (pack32 (padByte c i) (padByte c (i + 1)) (padByte c (i + 2)) (padByte c (i + 3))) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad32.left (SepLoad32.left ?_)
  have hlen := SimdJson.Proofs.Stage1Bridge.inputBytes_length c.input
  have hpad := hwf.padding_length
  have h := SepLoad32.of_pointsToBytesRO (a := c.buf + BitVec.ofNat 64 i)
    (P := (c.buf ↦ᵣ (SimdJson.Proofs.Stage1Bridge.inputBytes c.input ++ c.padding)) ∗ emp)
    (F := emp) (off := i) rfl (by simp; omega) rfl
  rw [sepConj_emp] at h
  exact h

/-- `ldrb wt, [xn, #imm]!`. -/
theorem nt_step_ldrb_pre {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 8}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W32 .B8 false (.gpr rt) (.PreIndex (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad8 (a + imm) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      (((s.writeReg64 (.gpr rn) (a + imm)).writeReg64 (.gpr rt) (v.zeroExtend 64)).setPC (base + k'))
      P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr8 (ea := a + imm) (wb := some (.gpr rn, a + imm)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

end SimdJson.Stage2
