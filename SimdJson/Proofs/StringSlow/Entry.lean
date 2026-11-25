import SimdJson.Proofs.StringSlow.Decodes

/-!
# `.Lstring_slow`: the entry and its two easy exits

`cmp x2, x3; b.hi .Lfail` rejects when the closing quote's entry was a sentinel (`σ.k` is the
number of indices; `stringAt` is `none`). `cmp x11, x8; b.ls .Lstring_copy_long` sends a string
without escape (`q ≤ σ.bs`) to the long copy; otherwise the code goes on with the escape loop
(`σ.bs < q`) at `0x19ec`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- Evaluate `readReg64` of a state built by `writeReg64` / `setPC` at concrete registers. -/
local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*] $(loc)?)

/-- The first two comparisons of `.Lstring_slow`, from a state `s` at the routine's entry with
    `x2`, `x3`, `x8`, `x11` as the contract says. -/
theorem string_slow_entry (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S)
    (d : Data) (s : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hwf : c.WellFormed) (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d
      (s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))))
    (hpc : s.pc = base + Stage2Labels.string_slow)
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)))
    (hx11 : s.readReg64 .x11 = BitVec.ofNat 64 (idxFinal c σ.k).toNat)
    (hnone : ¬ σ.k < c.indices.size → r = none)
    (hlong : ∀ (hk : σ.k < c.indices.size), c.indices[σ.k] ≤ σ.bs →
      ∀ s' : State, s'.pc = base + Stage2Labels.string_copy_long → Keeps [] s s' →
        Run base c entry r s' (LiveMemory base c entry d))
    (hesc : ∀ (hk : σ.k < c.indices.size), σ.bs < c.indices[σ.k] →
      ∀ s' : State, s'.pc = base + 0x19ec#64 → Keeps [] s s' →
        Run base c entry r s' (LiveMemory base c entry d)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold Run
  have hrun : s.status = .Running := by
    have := hinv.running; simpa [InvExceptPC] using this
  change s.pc = base + 0x19dc#64 at hpc
  have hf0 := stage2_fetch base stage2_decode_0x19dc
  have hf1 := stage2_fetch base stage2_decode_0x19e0
  have hf2 := stage2_fetch base stage2_decode_0x19e4
  have hf3 := stage2_fetch base stage2_decode_0x19e8
  have hok := hinv.ok
  have hkle : σ.k ≤ c.indices.size := hok.k_le
  have hnw := hwf.idx_no_wrap
  have hx3 : s.readReg64 (Reg.gpr 3#5) = c.idx + BitVec.ofNat 64 (4 * c.indices.size) := by
    have h := hinv.x3
    unfold InvExceptPC at h
    regs_simp [] at h
    exact h
  have hx8 := hinv.x8
  regs_simp [] at hx8
  wp_step
  wp_step
  have hkeep : ∀ (ps : PState) (pc : BitVec 64), Keeps [] s ((s.setPState ps).setPC pc) := by
    intro ps pc
    exact ⟨by simp [hrun], by simp, fun r _ => by simp, fun i => by simp⟩
  by_cases hk : σ.k < c.indices.size
  · have hc : ¬ (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
        (c.idx + BitVec.ofNat 64 (4 * (σ.k + 1))) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : c.idx.toNat < 2 ^ 64 := c.idx.isLt
      rw [Nat.mod_eq_of_lt (a := 4 * c.indices.size) (by omega),
        Nat.mod_eq_of_lt (a := 4 * (σ.k + 1)) (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_neg hc]
    wp_step
    wp_step
    have hq : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
      rw [idxFinal_toNat c hwf σ.k (by omega), if_pos hk]; simp [Array.getD, hk]
    have hqs : c.indices[σ.k] < c.input.size := (index_facts c.input).2 σ.k hk
    rw [hq]
    by_cases hb : c.indices[σ.k] ≤ σ.bs
    · have hc2 : (BitVec.ofNat 64 c.indices[σ.k]).ule (s.readReg64 Reg.x8) = true := by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
        have := hwf.size_lt_2GiB
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [if_pos hc2]
      exact hlong hk hb _ (by simp) (hkeep _ _)
    · have hc2 : ¬ (BitVec.ofNat 64 c.indices[σ.k]).ule (s.readReg64 Reg.x8) = true := by
        simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
        have := hwf.size_lt_2GiB
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [if_neg hc2]
      exact hesc hk (by omega) _ (by simp) (hkeep _ _)
  · have hkn : σ.k = c.indices.size := by omega
    have hc : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
        (c.idx + BitVec.ofNat 64 (4 * (σ.k + 1))) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : c.idx.toNat < 2 ^ 64 := c.idx.isLt
      rw [Nat.mod_eq_of_lt (a := 4 * c.indices.size) (by omega),
        Nat.mod_eq_of_lt (a := 4 * (σ.k + 1)) (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [if_pos hc, hnone hk]
    have hinv' := hinv
    unfold InvExceptPC at hinv'
    refine fail_exit base c entry d _ (by simp) (by simp [hrun]) ?_ hinv'.sp_aligned ?_ ?_ hinv'.sized
    · have := hinv'.sp; simpa using this
    · have := hinv'.x18; regs_simp [] at this; regs_simp [this]
    · intro i h1 h2; have := hinv'.vregs i h1 h2; simpa using this

end SimdJson.Stage2
