import SimdJson.Proofs.StringSlow.CopyLongMain

/-!
# `.Lstring_slow`: the contract, for strings without escape

`string_slow_noescape` is `StringSlowStatement` restricted to the strings the entry check sends to
`.Lstring_copy_long` (`q ≤ σ.bs`) or that the first comparison rejects (`σ.k = n`). The escape
loop (`.Lu_seg` …, `σ.bs < q`) is not covered yet: `string_slow_entry` hands it over at `0x19ec`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte index_facts stringAt)

/-- `InvExceptPC` only reads registers, vector registers, `sp` and the status. -/
theorem invExceptPC_congr {base : BitVec 64} {c : Call} {entry : State} {cont : Ctl} {σ : S}
    {d : Data} {s s' : State} (v : BitVec 64) (hcont : AfterScalar cont)
    (hinv : InvExceptPC base c entry cont σ d (s.writeReg64 .x2 v)) (hk : Keeps [] s s') :
    InvExceptPC base c entry cont σ d (s'.writeReg64 .x2 v) := by
  unfold InvExceptPC at hinv ⊢
  refine inv_congr_x30 hcont hinv (by simp) (by simp [hk.1]) (by simp [hk.2.1]) ?_ ?_
  · intro r _
    by_cases h2 : r = .x2
    · subst h2; regs_simp []
    · simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h2]
      exact hk.2.2.1 r (by simp)
  · intro i
    simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeReg64]
    exact hk.2.2.2 i

/-- **`.Lstring_slow` without escapes**: `StringSlowStatement` for a string whose closing quote
    is at or before the backslash cursor (or whose closing entry is a sentinel). -/
theorem string_slow_noescape :
    ∀ (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data) (s : State)
      (r : Option (Array UInt64 × Array UInt8)) (p : Nat),
      c.WellFormed → AfterScalar cont →
      InvExceptPC base c entry cont σ d
        (s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))) →
      s.pc = base + Stage2Labels.string_slow →
      s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)) →
      (inputOf c.input).idx.getD (σ.k - 1) 0 = p → byte (inputOf c.input) p = 0x22 →
      s.readReg64 .x9 = BitVec.ofNat 64 p →
      s.readReg64 .x11 = BitVec.ofNat 64 (idxFinal c σ.k).toNat →
      (σ.k < c.indices.size → (idxFinal c σ.k).toNat ≤ (s.readReg64 .x8).toNat →
        32 < (idxFinal c σ.k).toNat - p - 1 ∧
        s.readReg64 .x12 = BitVec.ofNat 64 ((idxFinal c σ.k).toNat - p - 1)) →
      σ.str.size + 3 ≤ 3 * (p + 1) →
      (∀ hk : σ.k < c.indices.size, c.indices[σ.k] ≤ σ.bs) →
      RoutineReturns base c entry cont r (s.readReg64 .x30) (stringAt (inputOf c.input) σ p) →
      Run base c entry r s (LiveMemory base c entry d) := by
  intro base c entry cont σ d s r p hwf hcont hinv hpc hx2 hp _hq hx9 hx11 hx12 hroom hnoesc hret
  refine string_slow_entry base c entry cont σ d s r p hwf hcont hinv hpc hx2 hx11 ?_ ?_ ?_
  · intro hk
    have : stringAt (inputOf c.input) σ p = none := by
      unfold stringAt; exact dif_neg hk
    rw [this] at hret
    exact hret
  · intro hk hb s' hpc' hk'
    have hq : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
      rw [idxFinal_toNat c hwf σ.k (by omega), if_pos hk]; simp [Array.getD, hk]
    have hqs : c.indices[σ.k] < c.input.size := (index_facts c.input).2 σ.k hk
    have h8 := hinv.x8
    simp only [InvExceptPC, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ (show Reg.x8 ≠ Reg.x2 by decide)] at h8
    have hle : (idxFinal c σ.k).toNat ≤ (s.readReg64 .x8).toNat := by rw [hq]; omega
    obtain ⟨hlen, hx12'⟩ := hx12 hk hle
    rw [hq] at hlen hx12'
    refine copy_long base c entry cont σ d s' r p hwf hcont
      (invExceptPC_congr _ hcont hinv hk') hpc' (by rw [hk'.2.2.1 _ (by simp)]; exact hx2) hk hp
      (by rw [hk'.2.2.1 _ (by simp)]; exact hx9) hlen
      (by rw [hk'.2.2.1 _ (by simp)]; exact hx12') hb hroom
      (by rw [hk'.2.2.1 _ (by simp)]; exact hret)
  · intro hk hb
    exact absurd (hnoesc hk) (by omega)

end SimdJson.Stage2
