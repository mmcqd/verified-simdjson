import SimdJson.Proofs.Stage2Basic
import SimdJson.Proofs.Stage2StringInterface

/-!
# Stage 2: strings and objects around `.Lstring_slow`

Site-generic lemmas for the `STRING` macro and the member-key code, and the string/object
handlers, taking the contract of `.Lstring_slow` (`StringSlowStatement`) as a hypothesis.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)
open SimdJson.Proofs.FlattenAsm (u32Buf)

set_option linter.literalFetch false

/-- Evaluate `readReg64` of a state built by `writeReg64` / `setPC` at concrete registers. -/
local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*])

/-! ## `STRING`: the routing prefix -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
gen_decodes stage2Tree stage2 [0x244 → 0x2d4]

/-- The routing prefix of **`STRING`** at the site `base + k` (`ldr w11, [x2], #4; cmp x11, x8;
    b.hi slow; sub w15, w11, w9; sub w12, w15, #1; cmp w12, #32; b.hi slow`), reading index entry
    `j` (the closing quote `q`, or a sentinel), with `w9 = p`. Either it branches to the slow
    label (`base + (k + 8) + o1`, or `base + (k + 24) + o2`, the same label `sl`), or it falls
    through to `base + (k + 28)` with `q ≤ x8` and the 32-bit length `≤ 32`. -/
theorem string_prefix_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (k o1 o2 sl : BitVec 64)
    (j p : Nat)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.ldr .W32 .W32 false (.gpr 11#5) (.PostIndex (.gpr 2#5) 4#64)))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 8#5) .LSL 0))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) = some (.bCond .HI o1))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.addSubShift .W32 .SUB (.gpr 15#5) (.gpr 11#5) (.gpr 9#5) .LSL 0))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.addSubImm .W32 .SUB (.gpr 12#5) (.gpr 15#5) 1#12 false))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 12#5) 32#12 false))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) = some (.bCond .HI o2))
    (hsl1 : base + (k + 8#64) + o1 = sl) (hsl2 : base + (k + 24#64) + o2 = sl)
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * j)) (hj : j < c.indices.size + 8)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p) (hp : p < 2 ^ 32)
    (hslow : ∀ s' : State, s'.pc = sl → Keeps [.x2, .x11, .x12, .x15] s s' →
      s'.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (j + 1)) →
      s'.readReg64 .x11 = BitVec.ofNat 64 (idxFinal c j).toNat →
      ((idxFinal c j).toNat ≤ (s.readReg64 .x8).toNat →
        32 < ((idxFinal c j).toNat + 2 ^ 32 - p - 1) % 2 ^ 32 ∧
        s'.readReg64 .x12 = BitVec.ofNat 64 (((idxFinal c j).toNat + 2 ^ 32 - p - 1) % 2 ^ 32)) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hfast : ∀ s' : State, s'.pc = base + (k + 28#64) → Keeps [.x2, .x11, .x12, .x15] s s' →
      s'.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (j + 1)) →
      s'.readReg64 .x11 = BitVec.ofNat 64 (idxFinal c j).toNat →
      (idxFinal c j).toNat ≤ (s.readReg64 .x8).toNat →
      ((idxFinal c j).toNat + 2 ^ 32 - p - 1) % 2 ^ 32 ≤ 32 →
      s'.readReg64 .x12 = BitVec.ofNat 64 (((idxFinal c j).toNat + 2 ^ 32 - p - 1) % 2 ^ 32) →
      s'.readReg64 .x15 = BitVec.ofNat 64 (((idxFinal c j).toNat + 2 ^ 32 - p) % 2 ^ 32) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  have hq : (idxFinal c j).toNat < 2 ^ 32 := (idxFinal c j).isLt
  have hz : BitVec.zeroExtend 64 (idxFinal c j) = BitVec.ofNat 64 (idxFinal c j).toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  have hx2' : c.idx + BitVec.ofNat 64 (4 * j) + 4#64 = c.idx + BitVec.ofNat 64 (4 * (j + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  refine step_ldr32_post4 hpc hrun hf0 hx2 (load_idx base c entry d j hj) rfl ?_
  rw [hx2', hz]
  generalize hQ : (idxFinal c j).toNat = q at *
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  by_cases h1 : (s.readReg64 (Reg.gpr 8#5)).ult (BitVec.ofNat 64 q) = true
  · rw [if_pos h1]
    refine hslow _ (by simp) ⟨by simp [hrun], by simp, ?_, by intro i; simp⟩ (by regs_simp [])
      (by regs_simp []) ?_
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a2, a11, a12, a15⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a2, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a11]
    · intro hle
      exfalso
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h1
      have : q % 2 ^ 64 = q := Nat.mod_eq_of_lt (by omega)
      have hx8 : (s.readReg64 .x8) = s.readReg64 (Reg.gpr 8#5) := rfl
      rw [hx8] at hle
      omega
  · rw [if_neg h1]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    have hT : (BitVec.truncate 32 (BitVec.ofNat 64 q) - BitVec.truncate 32 (BitVec.ofNat 64 p)).toNat =
        (q + 2 ^ 32 - p) % 2 ^ 32 := by
      simp only [BitVec.toNat_sub, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat]
      omega
    have hT1 : (BitVec.truncate 32 (BitVec.ofNat 64 q) - BitVec.truncate 32 (BitVec.ofNat 64 p) -
        1#32).toNat = (q + 2 ^ 32 - p - 1) % 2 ^ 32 := by
      rw [BitVec.toNat_sub, hT]; simp; omega
    have hw15 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 q) - BitVec.truncate 32 (BitVec.ofNat 64 p)) =
        BitVec.ofNat 64 ((q + 2 ^ 32 - p) % 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hT]; simp
    have hw12 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 q) - BitVec.truncate 32 (BitVec.ofNat 64 p) - 1#32) =
        BitVec.ofNat 64 ((q + 2 ^ 32 - p - 1) % 2 ^ 32) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, hT1]; simp
    have hle : q ≤ (s.readReg64 .x8).toNat := by
      simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h1
      have : q % 2 ^ 64 = q := Nat.mod_eq_of_lt (by omega)
      show q ≤ (s.readReg64 (Reg.gpr 8#5)).toNat
      omega
    rw [hw15, hw12]
    have hkeep : ∀ (v12 : BitVec 64) (ps : PState) (pc : BitVec 64),
        Keeps [.x2, .x11, .x12, .x15] s
          ((((((s.writeReg64 (Reg.gpr 2#5) (c.idx + BitVec.ofNat 64 (4 * (j + 1)))).writeReg64
            (Reg.gpr 11#5) (BitVec.ofNat 64 q)).writeReg64 (Reg.gpr 15#5)
            (BitVec.ofNat 64 ((q + 2 ^ 32 - p) % 2 ^ 32))).writeReg64 (Reg.gpr 12#5) v12).setPState
            ps).setPC pc) := by
      intro v12 ps pc
      refine ⟨by simp [hrun], by simp, ?_, by intro i; simp⟩
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      obtain ⟨a2, a11, a12, a15⟩ := hr
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a2, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a11,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15]
    by_cases h2 : 32 < (q + 2 ^ 32 - p - 1) % 2 ^ 32
    · have hc : (32#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 q) -
          BitVec.truncate 32 (BitVec.ofNat 64 p) - 1#32) = true := by
        simp only [BitVec.ult, decide_eq_true_eq, hT1]; simp; omega
      rw [if_pos hc]
      exact hslow _ (by simp) (hkeep _ _ _) (by regs_simp []) (by regs_simp [])
        (fun _ => ⟨h2, by regs_simp []⟩)
    · have hc : ¬ (32#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 q) -
          BitVec.truncate 32 (BitVec.ofNat 64 p) - 1#32) = true := by
        simp only [BitVec.ult, decide_eq_true_eq, hT1]; simp; omega
      rw [if_neg hc]
      exact hfast _ (by simp [BitVec.add_assoc]) (hkeep _ _ _) (by regs_simp []) (by regs_simp [])
        hle (by omega) (by regs_simp []) (by regs_simp [])

theorem step_bl {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {a o : BitVec 64} (hpc : s.pc = a) (hrun : s.status = .Running)
    (hfetch : prog.fetch a = some (.bl o))
    (hnext : SepWP prog target_pc ((s.writeReg64 .x30 (a + 4#64)).setPC (a + o)) P post oom) :
    SepWP prog target_pc s P post oom := by
  refine SepWP.step_pure (s' := (s.writeReg64 .x30 (a + 4#64)).setPC (a + o)) hpc hrun hfetch ?_
    rfl hnext
  subst hpc; cases s; rfl

theorem step_b {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {a o : BitVec 64} (hpc : s.pc = a) (hrun : s.status = .Running)
    (hfetch : prog.fetch a = some (.b o))
    (hnext : SepWP prog target_pc (s.setPC (a + o)) P post oom) :
    SepWP prog target_pc s P post oom := by
  refine SepWP.step_pure (s' := s.setPC (a + o)) hpc hrun hfetch ?_ rfl hnext
  subst hpc; cases s; rfl

/-- `Inv` at a control point after a scalar constrains no temporaries: it only needs the registers
    other than `x30` (and the flags) unchanged. -/
theorem inv_congr_x30 {base : BitVec 64} {c : Call} {entry : State} {ctl : Ctl} {σ : S} {d : Data}
    {s s' : State} (hctl : AfterScalar ctl) (hinv : Inv base c entry ctl σ d s)
    (hpc' : s'.pc = s.pc) (hrun' : s'.status = .Running) (hsp' : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x30] → s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) :
    Inv base c entry ctl σ d s' := by
  have k := hregs
  have hok' := hinv.ok
  refine
    { ok := hok', sized := hinv.sized, pc := hpc'.trans hinv.pc, running := hrun', sp := hsp'.trans hinv.sp,
      x18 := (k .x18 (by simp)).trans hinv.x18,
      vregs := fun i h1 h2 => (hv i).trans (hinv.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hinv.x0, x1 := (k .x1 (by simp)).trans hinv.x1,
      x2 := (k .x2 (by simp)).trans hinv.x2, x3 := (k .x3 (by simp)).trans hinv.x3,
      x4 := (k .x4 (by simp)).trans hinv.x4,
      x5 := (k .x5 (by simp)).trans hinv.x5,
      x6 := (k .x6 (by simp)).trans hinv.x6, x7 := (k .x7 (by simp)).trans hinv.x7,
      x16 := (k .x16 (by simp)).trans hinv.x16,
      x17 := (k .x17 (by simp)).trans hinv.x17, x28 := (k .x28 (by simp)).trans hinv.x28,
      x8 := by rw [k .x8 (by simp)]; exact hinv.x8,
      x29 := (k .x29 (by simp)).trans hinv.x29,
      v25 := by rw [hv]; exact hinv.v25,
      x9 := fun p hp => by rcases hctl with h | h | h <;> subst h <;> simp at hp,
      x19 := (k .x19 (by simp)).trans hinv.x19, x20 := (k .x20 (by simp)).trans hinv.x20,
      x21 := (k .x21 (by simp)).trans hinv.x21, x22 := (k .x22 (by simp)).trans hinv.x22,
      x23 := (k .x23 (by simp)).trans hinv.x23, x24 := (k .x24 (by simp)).trans hinv.x24,
      x25 := (k .x25 (by simp)).trans hinv.x25, x26 := (k .x26 (by simp)).trans hinv.x26,
      x27 := (k .x27 (by simp)).trans hinv.x27,
      v16 := (hv _).trans hinv.v16, v17 := (hv _).trans hinv.v17, v18 := (hv _).trans hinv.v18,
      v19 := (hv _).trans hinv.v19, v20 := (hv _).trans hinv.v20, v21 := (hv _).trans hinv.v21,
      v22 := (hv _).trans hinv.v22, v23 := (hv _).trans hinv.v23, v24 := (hv _).trans hinv.v24,
      tape := hinv.tape,
      str := hinv.str, sp_aligned := hinv.sp_aligned }

theorem inv_x30 {base : BitVec 64} {c : Call} {entry : State} {ctl : Ctl} {σ : S} {d : Data}
    {s : State} (v : BitVec 64) (hctl : AfterScalar ctl) (hinv : Inv base c entry ctl σ d s) :
    Inv base c entry ctl σ d (s.writeReg64 .x30 v) := by
  refine inv_congr_x30 hctl hinv (by simp) (by simp [hinv.running]) (by simp) ?_ (fun i => by simp)
  intro r hr
  have : r ≠ .x30 := by intro h; subst h; simp at hr
  rw [Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]

/-- **The slow label of a `STRING` site** (`bl .Lstring_slow; b cont`): given the routine's
    contract, the state the prefix leaves there finishes correctly. `cont` is where the site
    continues after the string (an `AfterScalar` control point, reached by the `b`). -/
theorem string_slow_site (hSlow : StringSlowStatement)
    (base : BitVec 64) (c : Call) (entry : State) (cont : Ctl) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat) (sl o3 o4 : BitVec 64)
    (hwf : c.WellFormed) (hcont : AfterScalar cont)
    (hpc : s.pc = sl) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch sl = some (.bl o3))
    (hf1 : (machineCode base).fetch (sl + 4#64) = some (.b o4))
    (ho3 : sl + o3 = base + Stage2Labels.string_slow)
    (ho4 : sl + 4#64 + o4 = ctlPC base (inputOf c.input) cont)
    (hinv : InvExceptPC base c entry cont σ d (s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))))
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)))
    (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p) (hq : byte (inputOf c.input) p = 0x22)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx11 : s.readReg64 .x11 = BitVec.ofNat 64 (idxFinal c σ.k).toNat)
    (hx12 : σ.k < c.indices.size → (idxFinal c σ.k).toNat ≤ (s.readReg64 .x8).toNat →
      32 < (idxFinal c σ.k).toNat - p - 1 ∧
      s.readReg64 .x12 = BitVec.ofNat 64 ((idxFinal c σ.k).toNat - p - 1))
    (hroom : σ.str.size + 3 ≤ 3 * (p + 1))
    (hafter : match stringAt (inputOf c.input) σ p with
      | some σ' => ∀ (d' : Data) (s' : State), Inv base c entry cont σ' d' s' →
          Run base c entry r s' (LiveMemory base c entry d')
      | none => r = none) :
    Run base c entry r s (LiveMemory base c entry d) := by
  unfold Run
  refine step_bl hpc hrun hf0 ?_
  rw [ho3]
  have hx30 : ((s.writeReg64 .x30 (sl + 4#64)).setPC (base + Stage2Labels.string_slow)).readReg64 .x30
      = sl + 4#64 := by regs_simp []
  refine hSlow base c entry cont σ d _ r p hwf hcont ?_ (by simp) (by regs_simp [hx2]) hp hq
    (by regs_simp [hx9]) (by regs_simp [hx11]) ?_ hroom ?_
  · -- `x30` and `pc` are not in `Inv`
    unfold InvExceptPC at hinv ⊢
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
      refine step_b hpc' (by have := hinv'.running; simpa using this) hf1 ?_
      rw [ho4]
      exact hafter d' _ hinv'
    · rename_i hσ
      rw [hσ] at hafter
      exact hafter

end SimdJson.Stage2
