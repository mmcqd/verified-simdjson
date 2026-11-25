import SimdJson.Proofs.ObjKey.Tail

/-!
# Stage 2 objects: the slow path of a member key

`KEY_STUB n` is `bl .Lstring_slow; b .Lkb n`: unlike the value sites, whose stub continues at a
control point, the key's stub returns to the rest of `OBJ_KEY` (`back`). `ok_key_slow_site` is
`string_slow_site` with that continuation.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- `InvExceptPC` at a control point after a scalar survives the `STRING` prefix (which writes
    `x2, x11, x12, x15` and the flags) once `x2` is put back. -/
theorem ok_inv_except_restore {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S}
    {d : Data} {s s' : State} {v : BitVec 64} (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d s)
    (hkeep : Keeps [.x2, .x11, .x12, .x15] s s') (hx2 : s.readReg64 .x2 = v) :
    InvExceptPC base c entry cont σ d (s'.writeReg64 .x2 v) := by
  obtain ⟨hrun', hsp', hr', hv'⟩ := hkeep
  unfold InvExceptPC at hinv ⊢
  refine inv_transfer hinv hinv.ok (by simp) (by simp [hrun']) (by simp [hsp']) ?_
    (fun i => by simp [hv']) ?_ ?_ ?_ rfl rfl rfl rfl rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a2, a9, a10, a11, a12, a13, a14, a15, a29⟩ := hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a2]
    exact hr' r (by simp [a2, a11, a12, a15])
  · regs_simp []; rw [← hx2]; have := hinv.x2; simpa using this
  · have h29 := hr' .x29 (by simp)
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _
      (show Reg.x29 ≠ Reg.x2 by decide), h29]
    have := hinv.x29; simpa using this
  · intro p hp
    rcases hcont with h | h | h <;> subst h <;> simp at hp

/-- **The slow label of a member key** (`KEY_STUB`: `bl .Lstring_slow; b back`): given the
    routine's contract, the state the `STRING` prefix leaves there finishes correctly, provided
    the rest of `OBJ_KEY` (from `back`, with the frame of `Inv` for the state after the key
    string) does. -/
theorem ok_key_slow_site (hSlow : StringSlowStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat) (sl o3 o4 back : BitVec 64)
    (hwf : c.WellFormed)
    (hpc : s.pc = sl) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch sl = some (.bl o3))
    (hf1 : (machineCode base).fetch (sl + 4#64) = some (.b o4))
    (ho3 : sl + o3 = base + Stage2Labels.string_slow)
    (ho4 : sl + 4#64 + o4 = back)
    (hinv : InvExceptPC base c entry .objCont σ d
      (s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))))
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)))
    (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p) (hq : byte (inputOf c.input) p = 0x22)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx11 : s.readReg64 .x11 = BitVec.ofNat 64 (idxFinal c σ.k).toNat)
    (hx12 : σ.k < c.indices.size → (idxFinal c σ.k).toNat ≤ (s.readReg64 .x8).toNat →
      32 < (idxFinal c σ.k).toNat - p - 1 ∧
      s.readReg64 .x12 = BitVec.ofNat 64 ((idxFinal c σ.k).toNat - p - 1))
    (hroom : σ.str.size + 3 ≤ 3 * (p + 1))
    (hafter : match stringAt (inputOf c.input) σ p with
      | some σ' => ∀ (d' : Data) (s' : State), InvExceptPC base c entry .objCont σ' d' s' →
          s'.pc = back → Run base c entry r s' (LiveMemory base c entry d')
      | none => r = none) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hcont : AfterScalar .objCont := Or.inr (Or.inl rfl)
  unfold Run
  refine step_bl hpc hrun hf0 ?_
  rw [ho3]
  have hx30 : ((s.writeReg64 .x30 (sl + 4#64)).setPC (base + Stage2Labels.string_slow)).readReg64 .x30
      = sl + 4#64 := by regs_simp []
  refine hSlow base c entry .objCont σ d _ r p hwf hcont ?_ (by simp) (by regs_simp [hx2]) hp hq
    (by regs_simp [hx9]) (by regs_simp [hx11]) ?_ hroom ?_
  · unfold InvExceptPC at hinv ⊢
    refine inv_congr_x30 hcont hinv (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp)
    intro r hr
    have h30 : r ≠ .x30 := by intro h; subst h; simp at hr
    by_cases h2 : r = .x2
    · subst h2; regs_simp []
    · simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h2,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ h30]
  · intro hk hle
    have := hx12 hk (by simpa using hle)
    exact ⟨this.1, by regs_simp [this.2]⟩
  · rw [hx30]
    unfold RoutineReturns
    split
    · rename_i σ' hσ
      rw [hσ] at hafter
      intro d' s' hinv' hpc'
      have hrun' : s'.status = .Running := by have := hinv'.running; simpa using this
      refine step_b hpc' hrun' hf1 ?_
      rw [ho4]
      refine hafter d' _ ?_ (by simp)
      unfold InvExceptPC at hinv' ⊢
      rw [ProofLib.State.setPC_setPC]
      exact hinv'
    · rename_i hσ
      rw [hσ] at hafter
      exact hafter

end SimdJson.Stage2
