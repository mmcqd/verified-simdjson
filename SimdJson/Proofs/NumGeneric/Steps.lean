import SimdJson.Proofs.NumGeneric.Basic

/-!
# `.Lnum_generic`: step wrappers
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated

/-- `ldrb wt, [xn]`. -/
theorem ng_gen_step_ldrb {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt rn : BitVec 5} {v : BitVec 8}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W32 .B8 false (.gpr rt) (.Offset (.gpr rn) 0#64)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad8 a P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) (v.zeroExtend 64)).setPC (base + k'))
      P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr8 (ea := a) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, State.writeReg, BitVec.add_assoc]

/-- `t` differs from `s` only in the registers `ws`, `v0`–`v4`, the flags and the pc. -/
structure NgK (ws : List Reg) (s t : State) : Prop where
  run : t.status = .Running
  sp : t.sp = s.sp
  regs : ∀ r : Reg, r ∉ ws → t.readReg64 r = s.readReg64 r
  vregs : ∀ i : BitVec 5, 5 ≤ i.toNat → t.readVReg128 i = s.readVReg128 i

theorem NgK.trans {ws : List Reg} {s t u : State} (h1 : NgK ws s t) (h2 : NgK ws t u) : NgK ws s u :=
  ⟨h2.run, h2.sp.trans h1.sp, fun r hr => (h2.regs r hr).trans (h1.regs r hr),
    fun i hi => (h2.vregs i hi).trans (h1.vregs i hi)⟩

theorem NgK.mono {ws ws' : List Reg} {s t : State} (h : NgK ws s t) (hw : ∀ r ∈ ws, r ∈ ws') :
    NgK ws' s t :=
  ⟨h.run, h.sp, fun r hr => h.regs r (fun h' => hr (hw r h')), h.vregs⟩

theorem NgK.refl (ws : List Reg) {s : State} (h : s.status = .Running) : NgK ws s s :=
  ⟨h, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem NgK.toG {ws : List Reg} {s t : State} (h : NgK ws s t) (hw : ∀ r ∈ ws, r ∈ ng_genWs) :
    NgKeeps s t :=
  ⟨h.run, h.sp, fun r hr => h.regs r (fun h' => hr (hw r h')), h.vregs⟩

theorem ng_vreg_ne_of_ge5 {i : BitVec 5} (hi : 5 ≤ i.toNat) :
    i ≠ 0#5 ∧ i ≠ 1#5 ∧ i ≠ 2#5 ∧ i ≠ 3#5 ∧ i ≠ 4#5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> simp at hi

/-- The routine's flag word `w15`: bit 0 float, bit 1 root, bit 2 integer overflow. -/
def ngFl (f r o : Bool) : BitVec 64 :=
  BitVec.ofNat 64 ((if f then 1 else 0) + (if r then 2 else 0) + (if o then 4 else 0))

theorem ngFl_ovf (f r o c : Bool) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (ngFl f r o) ||| (if c then 0#32 else 1#32) <<< 2) =
      ngFl f r (o || !c) := by
  cases f <;> cases r <;> cases o <;> cases c <;> rfl

end SimdJson.Stage2
