import SimdJson.Proofs.Fb.Mem

/-!
# Exact fallback: step wrappers for the byte accesses of the scan
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated

/-- `ldrb wt, [xn]`. -/
theorem fb_step_ldrb0 {prog : Program} {target_pc : BitVec 64}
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

/-- `strb wt, [xn, xm]`. -/
theorem fb_step_strb_reg {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a b : BitVec 64} {rt rn rm : BitVec 5} {v : BitVec 8}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.str .B8 (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 0)))
    (hrn : s.readReg64 (.gpr rn) = a) (hrm : s.readReg64 (.gpr rm) = b)
    (hv : (s.readReg32 (.gpr rt)).truncate 8 = v)
    (hstore : SepStore8 (a + b) v P P') (hk : k + 4#64 = k')
    (hnext : ∀ m' : Memory, SepWP prog target_pc ((s.setPC (base + k')).setMem m') P' post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_str8 (ea := a + b) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn, hrm, extendVal]) hv hstore ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `strb wt, [xn]`. -/
theorem fb_step_strb0 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt rn : BitVec 5} {v : BitVec 8}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.str .B8 (.gpr rt) (.Offset (.gpr rn) 0#64)))
    (hrn : s.readReg64 (.gpr rn) = a)
    (hv : (s.readReg32 (.gpr rt)).truncate 8 = v)
    (hstore : SepStore8 a v P P') (hk : k + 4#64 = k')
    (hnext : ∀ m' : Memory, SepWP prog target_pc ((s.setPC (base + k')).setMem m') P' post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_str8 (ea := a) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hv hstore ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- The digit bytes hold `digs` (most significant first) in their first `digs.length` bytes. -/
def FbDigs (dg : List (BitVec 8)) (digs : List Nat) : Prop :=
  dg.length = 784 ∧ ∀ j, j < digs.length → dg.getD j 0#8 = BitVec.ofNat 8 (digs.getD j 0)

theorem fbDigs_nil (dg : List (BitVec 8)) (h : dg.length = 784) : FbDigs dg [] :=
  ⟨h, fun j hj => by simp at hj⟩

/-- Writing digit `x` at position `digs.length`. -/
theorem fbDigs_push {dg : List (BitVec 8)} {digs : List Nat} (h : FbDigs dg digs) (x : Nat)
    (hlen : digs.length < 784) :
    FbDigs (ByteSlice.write8 dg digs.length (BitVec.ofNat 8 x)) (digs ++ [x]) := by
  refine ⟨by rw [ByteSlice.write8_length _ _ _ (by rw [h.1]; omega), h.1], fun j hj => ?_⟩
  rw [ByteSlice.getD_write8 _ _ _ _ _ (by rw [h.1]; omega)]
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hj' : j = digs.length
  · subst hj'; simp
  · rw [if_neg hj', h.2 j (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

/-- The store of a digit into the digit bytes. -/
theorem fb_store_digit {a : BitVec 64} {dg : List (BitVec 8)} {Q : SepProp} (n : Nat)
    (v : BitVec 8) (hn : n < dg.length) :
    SepStore8 (a + 1216#64 + BitVec.ofNat 64 n) v (((a + 1216#64) ↦ₛ dg) ∗ Q)
      (((a + 1216#64) ↦ₛ ByteSlice.write8 dg n v) ∗ Q) :=
  SepStore8.of_pointsToBytes rfl (by omega) rfl

/-- A load of a digit byte. -/
theorem fb_load_digit {a : BitVec 64} {dg : List (BitVec 8)} {Q : SepProp} (n : Nat)
    (hn : n < dg.length) :
    SepLoad8 (a + 1216#64 + BitVec.ofNat 64 n) (((a + 1216#64) ↦ₛ dg) ∗ Q) (dg.getD n 0#8) :=
  SepLoad8.of_pointsToBytes rfl (by omega) rfl

end SimdJson.Stage2
