import SimdJson.Proofs.Start.First
import SimdJson.Proofs.Stage2StrHandlers
import SimdJson.Proofs.Stage2StrInline

/-!
# Stage 2 entry: the root string (`.Lroot_string`)

`STRING .Lroot_string_slow; b .Ldocument_end` at `0x1918`, and `.Lroot_string_slow`
(`bl .Lstring_slow`, falling through into `.Ldocument_end`), with `cont := .docEnd`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt initial)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem st_setPC_self (s : State) (a : BitVec 64) (h : s.pc = a) : s.setPC a = s := by
  subst h; cases s; rfl

/-- **`.Lroot_string_slow`**: `bl .Lstring_slow`, returning straight into `.Ldocument_end`. -/
theorem st_root_string_slow (hSlow : StringSlowStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat) (hwf : c.WellFormed)
    (hpc : s.pc = base + Stage2Labels.root_string_slow) (hrun : s.status = .Running)
    (hinv : InvExceptPC base c entry .docEnd σ d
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
      | some σ' => ∀ (d' : Data) (s' : State), Inv base c entry .docEnd σ' d' s' →
          Run base c entry r s' (LiveMemory base c entry d')
      | none => r = none) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hf0 := stage2_fetch base st_decode_0x1978
  unfold Run
  refine step_bl hpc hrun hf0 ?_
  have ho3 : base + Stage2Labels.root_string_slow + 0x64#64 = base + Stage2Labels.string_slow := by
    simp only [Stage2Labels.root_string_slow, Stage2Labels.string_slow]; bv_omega
  rw [ho3]
  have hx30 : ((s.writeReg64 .x30 (base + Stage2Labels.root_string_slow + 4#64)).setPC
      (base + Stage2Labels.string_slow)).readReg64 .x30 =
      base + Stage2Labels.root_string_slow + 4#64 := by regs_simp []
  refine hSlow base c entry .docEnd σ d _ r p hwf (Or.inr (Or.inr rfl)) ?_ (by simp)
    (by regs_simp [hx2]) hp hq (by regs_simp [hx9]) (by regs_simp [hx11]) ?_ hroom ?_
  · unfold InvExceptPC at hinv ⊢
    refine inv_congr_x30 (Or.inr (Or.inr rfl)) hinv (by simp) (by simp [hrun]) (by simp) ?_
      (fun i => by simp)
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
      have hdoc : s'.pc = ctlPC base (inputOf c.input) .docEnd := by
        rw [hpc']; simp only [ctlPC, Stage2Labels.root_string_slow, Stage2Labels.document_end]
        bv_omega
      unfold InvExceptPC at hinv'
      rw [st_setPC_self s' _ hdoc] at hinv'
      exact hafter d' s' hinv'
    · rename_i hσ
      rw [hσ] at hafter
      exact hafter

/-- The string outcome of `start` for a root string at `p`. -/
abbrev st_strOut (inp : Input) (σ : S) (p : Nat) : Outcome :=
  match stringAt inp σ p with
  | none => .fail
  | some s => .next .docEnd s

set_option maxHeartbeats 1000000 in
/-- **`.Lroot_string`** (`0x1918`): the root is a string whose opening quote is at `p`. -/
theorem st_root_string (hSlow : StringSlowStatement) (base : BitVec 64) (c : Call)
    (entry : State) (d : Data) (s : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hwf : c.WellFormed) (hpc : s.pc = base + Stage2Labels.root_string)
    (hinv : InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p) (hp : (inputOf c.input).idx.getD 0 0 = p)
    (hq : byte (inputOf c.input) p = 0x22)
    (hres : Result (inputOf c.input) (st_strOut (inputOf c.input) (st_σ1 (inputOf c.input)) p) r)
    (hcont : Continues base c entry r
      (st_strOut (inputOf c.input) (st_σ1 (inputOf c.input)) p)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  generalize hσ : st_σ1 (inputOf c.input) = σ at *
  have hσk : σ.k = 1 := by rw [← hσ]
  have hσstr : σ.str.size = 0 := by rw [← hσ]; rfl
  have hinv0 := hinv
  unfold InvExceptPC at hinv0
  have hok := hinv0.ok
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hvp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p := by rw [hσk]; exact hp
  have hroom : σ.str.size + 3 ≤ 3 * (p + 1) := by omega
  have hp32 : p < 2 ^ 32 := by
    have h2 : c.indices[0] < c.input.size := (index_facts c.input).2 0 hn0
    rw [← hp, idx_getD_eq c hn0]; omega
  have hrun : s.status = .Running := by have := hinv0.running; simpa using this
  have hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ.k) := by
    have := hinv0.x2; simpa using this
  have hmv : ∀ s' : State, Keeps [.x2, .x11, .x12, .x15] s s' →
      InvExceptPC base c entry .docEnd σ d (s'.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))) := by
    intro s' hk
    obtain ⟨h1, h2, h3, h4⟩ := hk
    refine st_invx_move hinv (by simp [h1]) (by simp [h2]) ?_ (fun i => by simp [h4])
    intro r hr
    by_cases h2r : r = .x2
    · subst h2r; regs_simp [hx2]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h2r]
      exact h3 r (by simp [h2r, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.2.2])
  unfold Run
  refine string_prefix_spec base c entry d s 0x1918#64 _ _ (base + 0x1978#64) σ.k p hpc
    hrun (stage2_fetch base st_decode_0x1918) (stage2_fetch base st_decode_0x191c)
    (stage2_fetch base st_decode_0x1920) (stage2_fetch base st_decode_0x1924)
    (stage2_fetch base st_decode_0x1928) (stage2_fetch base st_decode_0x192c)
    (stage2_fetch base st_decode_0x1930) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
    hx2 (by omega) hx9 hp32 ?_ ?_
  · -- the slow label
    intro s' hpc' hk' hx2' hx11' hx12'
    have hx8 : s'.readReg64 .x8 = s.readReg64 .x8 := hk'.2.2.1 .x8 (by simp)
    refine st_root_string_slow hSlow base c entry σ d s' r p hwf hpc' hk'.1 (hmv s' hk') hx2'
      hvp hq (by rw [hk'.2.2.1 .x9 (by simp)]; exact hx9) hx11' ?_ hroom ?_
    · intro hk hle
      have hm := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hk
      have e1 : (idxFinal c σ.k).toNat = (inputOf c.input).idx.getD σ.k 0 := by
        rw [idxFinal_toNat c hwf σ.k hn0, if_pos hk]; rfl
      have hq32 := (idxFinal c σ.k).isLt
      rw [hx8] at hle
      obtain ⟨a, b⟩ := hx12' hle
      have e : ((idxFinal c σ.k).toNat + 2 ^ 32 - p - 1) % 2 ^ 32 =
          (idxFinal c σ.k).toNat - p - 1 := by omega
      rw [e] at a b
      exact ⟨a, b⟩
    · split
      · rename_i σ' hσ'
        intro d' s'' hi
        refine hcont _ _ d' s'' ?_ hi
        simp only [st_strOut, hσ']
        exact Reach.here _ _
      · rename_i hσ'
        simp only [st_strOut, hσ'] at hres
        exact result_fail hres
  · -- the inline copy, then `b .Ldocument_end`
    intro s' hpc' hk' hx2' hx11' hle hlen hx12 hx15
    refine string_inline_spec base c entry .docEnd σ d s' 0x1918#64 p hwf (Or.inr (Or.inr rfl))
      hpc' hk'.1 (stage2_fetch base st_decode_0x1934) (stage2_fetch base st_decode_0x1938) (stage2_fetch base st_decode_0x193c) (stage2_fetch base st_decode_0x1940) (stage2_fetch base st_decode_0x1944) (stage2_fetch base st_decode_0x1948) (stage2_fetch base st_decode_0x194c) (stage2_fetch base st_decode_0x1950) (stage2_fetch base st_decode_0x1954) (stage2_fetch base st_decode_0x1958) (stage2_fetch base st_decode_0x195c) (stage2_fetch base st_decode_0x1960) (stage2_fetch base st_decode_0x1964) (stage2_fetch base st_decode_0x1968) (stage2_fetch base st_decode_0x196c) (stage2_fetch base st_decode_0x1970) (hmv s' hk') hx2' hvp (by rw [hk'.2.2.1 .x9 (by simp)]; exact hx9)
      (by rw [hk'.2.2.1 .x8 (by simp)]; exact hle) hlen hx12 hx15 hroom ?_
    intro σ' d' s'' hσ' hinv' hpc''
    have hfb := stage2_fetch base st_decode_0x1974
    have hrun'' : s''.status = .Running := by
      unfold InvExceptPC at hinv'; have := hinv'.running; simpa using this
    refine step_b (by rw [hpc'']; rfl) hrun'' hfb ?_
    unfold InvExceptPC at hinv'
    have hdoc : (s''.setPC (base + 0x1974#64 + 8#64)) =
        s''.setPC (ctlPC base (inputOf c.input) .docEnd) := by
      simp only [ctlPC, Stage2Labels.document_end, BitVec.add_assoc, BitVec.reduceAdd]
    rw [hdoc]
    refine hcont _ _ d' _ ?_ hinv'
    simp only [st_strOut, hσ']
    exact Reach.here _ _

end SimdJson.Stage2
