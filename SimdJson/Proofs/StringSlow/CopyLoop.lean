import SimdJson.Proofs.StringSlow.Mem

/-!
# `.Lstring_copy_long`: the block loop

```
1:  ldp  q0, q1, [x13], #32      // 0x1d28
    stp  q0, q1, [x14], #32
    umin v2.16b, v2.16b, v0.16b
    umin v2.16b, v2.16b, v1.16b
    subs x15, x15, #32
    b.hi 1b
```
Iteration `j` copies input bytes `[p + 1 + 32 j, p + 1 + 32 j + 32)` to `dst + 32 j` and folds
them into `v2`; it runs while more than 32 bytes remain.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- `readReg64` through `writeReg64` / `writeVReg128` / `setMem` / `setPC` chains. -/
local macro "rregs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    ProofLib.State.readReg64_writeVReg128, Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false,
    false_or, or_self, $ts,*])

/-- A stretch of code that writes only the registers `ws` and the vector registers `vs`. -/
def KeepsV (ws : List Reg) (vs : List (BitVec 5)) (s s' : State) : Prop :=
  s'.status = .Running ∧ s'.sp = s.sp ∧
  (∀ r : Reg, r ∉ ws → s'.readReg64 r = s.readReg64 r) ∧
  (∀ i : BitVec 5, i ∉ vs → s'.readVReg128 i = s.readVReg128 i)

theorem KeepsV.trans {ws : List Reg} {vs : List (BitVec 5)} {s t u : State}
    (h1 : KeepsV ws vs s t) (h2 : KeepsV ws vs t u) : KeepsV ws vs s u :=
  ⟨h2.1, h2.2.1.trans h1.2.1, fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
    fun i hi => (h2.2.2.2 i hi).trans (h1.2.2.2 i hi)⟩

/-- Some byte of the string (`ib` from `p + 1`, length `len`) in the positions `P` is a control
    character. -/
def CtrlIn (ib : List (BitVec 8)) (a len : Nat) (P : Nat → Prop) : Prop :=
  ∃ t, t < len ∧ P t ∧ (ib.getD (a + t) 0#8).toNat < 0x20

theorem low_iter (ib : List (BitVec 8)) (a len j : Nat) (v : BitVec 128)
    (hv : Low v ↔ CtrlIn ib a len (fun t => t < 32 * j ∨ len - 32 ≤ t)) (hj : 32 * (j + 1) < len) :
    Low (umin16 (umin16 v (vec16 ib (a + 32 * j))) (vec16 ib (a + 32 * j + 16))) ↔
      CtrlIn ib a len (fun t => t < 32 * (j + 1) ∨ len - 32 ≤ t) := by
  rw [low_umin16, low_umin16, low_vec16, low_vec16, hv]
  unfold CtrlIn
  constructor
  · rintro ((⟨t, h1, h2, h3⟩ | ⟨u, hu, h⟩) | ⟨u, hu, h⟩)
    · exact ⟨t, h1, by omega, h3⟩
    · exact ⟨32 * j + u, by omega, by omega, by rw [← Nat.add_assoc]; exact h⟩
    · exact ⟨32 * j + 16 + u, by omega, by omega, by
        rw [show a + (32 * j + 16 + u) = a + 32 * j + 16 + u by omega]; exact h⟩
  · rintro ⟨t, h1, h2, h3⟩
    by_cases ht : t < 32 * j ∨ len - 32 ≤ t
    · exact Or.inl (Or.inl ⟨t, h1, ht, h3⟩)
    · by_cases ht2 : t < 32 * j + 16
      · exact Or.inl (Or.inr ⟨t - 32 * j, by omega, by
          rw [show a + 32 * j + (t - 32 * j) = a + t by omega]; exact h3⟩)
      · exact Or.inr ⟨t - 32 * j - 16, by omega, by
          rw [show a + 32 * j + 16 + (t - 32 * j - 16) = a + t by omega]; exact h3⟩

/-- `subs x15, x15, #32; b.hi 1b` at `0x1d38`. -/
theorem loop_tail {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (S : State) (v : BitVec 64) (ws : List Reg) (vs : List (BitVec 5))
    (sref : State) (hS : KeepsV ws vs sref S) (hws : Reg.x15 ∈ ws)
    (hpc : S.pc = base + 0x1d38#64) (h15 : S.readReg64 .x15 = v)
    (hback : 32 < v.toNat → ∀ S' : State, S'.pc = base + 0x1d28#64 → KeepsV ws vs sref S' →
      KeepsV [.x15] [] S S' →
      S'.readReg64 .x15 = v - 32#64 → SepWP (machineCode base) target_pc S' P post)
    (hout : v.toNat ≤ 32 → ∀ S' : State, S'.pc = base + 0x1d40#64 → KeepsV ws vs sref S' →
      KeepsV [.x15] [] S S' → SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hrun : S.status = .Running := hS.1
  have hf4 := stage2_fetch base stage2_decode_0x1d38
  have hf5 := stage2_fetch base stage2_decode_0x1d3c
  have h15' : S.readReg64 (Reg.gpr 15#5) = v := h15
  wp_step
  wp_step
  have hk0 : ∀ (ps : PState) (pc : BitVec 64), KeepsV [.x15] [] S
      (((S.writeReg64 (Reg.gpr 15#5) (v - 32#64)).setPState ps).setPC pc) := by
    intro ps pc
    refine ⟨by simp [hrun], by simp, ?_, fun i _ => by simp⟩
    intro r hr
    have : r ≠ .x15 := by intro h; subst h; simp at hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]
  have hk : ∀ (ps : PState) (pc : BitVec 64), KeepsV ws vs sref
      (((S.writeReg64 (Reg.gpr 15#5) (v - 32#64)).setPState ps).setPC pc) := by
    intro ps pc
    refine KeepsV.trans hS ⟨by simp [hrun], by simp, ?_, fun i _ => by simp⟩
    intro r hr
    have : r ≠ .x15 := by intro h; subst h; exact hr hws
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]
  by_cases hc : (32#64).ult v = true
  · rw [if_pos hc]
    have h32 : 32 < v.toNat := by simp [BitVec.ult] at hc; exact hc
    exact hback h32 _ (by simp) (hk _ _) (hk0 _ _) (by regs_simp [])
  · rw [if_neg hc]
    have h32 : v.toNat ≤ 32 := by simp [BitVec.ult] at hc; exact hc
    exact hout h32 _ (by simp) (hk _ _) (hk0 _ _)

/-- **The block loop**, from iteration `j` (by induction on the number of iterations left):
    hands the state at `0x1d40` (after the last iteration `j' - 1`) to `hexit`. -/
theorem copy_loop (base : BitVec 64) (c : Call) (entry : State) (r : Option (Array UInt64 × Array UInt8))
    (hwf : c.WellFormed) (a len dst : Nat) (d : Data) (sref : State)
    (hin : a + len + 32 ≤ (inBuf c).length) (hroom : dst + len + 32 ≤ d.str.length)
    (hexit : ∀ (j' : Nat) (st : State), st.pc = base + 0x1d40#64 →
      KeepsV [.x13, .x14, .x15] [0#5, 1#5, 2#5] sref st →
      32 * j' < len → len ≤ 32 * j' + 32 →
      st.readReg64 .x13 = c.buf + BitVec.ofNat 64 (a + 32 * j') →
      st.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (dst + 32 * j') →
      (Low (st.readVReg128 2#5) ↔ CtrlIn (inBuf c) a len (fun t => t < 32 * j' ∨ len - 32 ≤ t)) →
      Run base c entry r st
        (LiveMemory base c entry { d with str := blit d.str (inBuf c) dst a (32 * j') })) :
    ∀ (n j : Nat) (st : State), len - 32 * (j + 1) ≤ 32 * n →
      st.pc = base + 0x1d28#64 →
      KeepsV [.x13, .x14, .x15] [0#5, 1#5, 2#5] sref st →
      32 * (j + 1) < len →
      st.readReg64 .x13 = c.buf + BitVec.ofNat 64 (a + 32 * j) →
      st.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (dst + 32 * j) →
      st.readReg64 .x15 = BitVec.ofNat 64 (len - 32 * (j + 1)) →
      (Low (st.readVReg128 2#5) ↔ CtrlIn (inBuf c) a len (fun t => t < 32 * j ∨ len - 32 ≤ t)) →
      Run base c entry r st
        (LiveMemory base c entry { d with str := blit d.str (inBuf c) dst a (32 * j) }) := by
  intro n
  induction n with
  | zero => intro j st hn; omega
  | succ n ih =>
    intro j st hn hpc hk hj h13 h14 h15 hlow
    unfold Run
    have hrun : st.status = .Running := hk.1
    have hf0 := stage2_fetch base stage2_decode_0x1d28
    have hf1 := stage2_fetch base stage2_decode_0x1d2c
    have hf2 := stage2_fetch base stage2_decode_0x1d30
    have hf3 := stage2_fetch base stage2_decode_0x1d34
    have hf4 := stage2_fetch base stage2_decode_0x1d38
    have hf5 := stage2_fetch base stage2_decode_0x1d3c
    refine step_ldpQ_in (wb := some (.gpr 13#5, c.buf + BitVec.ofNat 64 (a + 32 * j) + 32#64))
      base c entry _ (a + 32 * j) hpc hrun hf0 rfl (by simp [evalAddrMode, h13]) (by omega) ?_
    refine step_stpQ_str (wb := some (.gpr 14#5, c.strbuf + BitVec.ofNat 64 (dst + 32 * j) + 32#64))
      base c entry _ (dst + 32 * j) (by simp) (by simp [hrun]) hf1 rfl
      (by simp [evalAddrMode, applyWriteback, h14]) (by simp [blit_length]; omega) ?_
    intro m
    simp only [applyWriteback, ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128,
      ProofLib.State.readVReg128_writeReg64]
    simp (config := {decide := true}) only [↓reduceIte]
    rw [write32B_blit _ _ _ _ _ (by omega)]
    refine step_umin16 (by simp) (by simp [hrun]) hf2 rfl ?_
    refine step_umin16 (by simp) (by simp [hrun]) hf3 rfl ?_
    have e13 : c.buf + BitVec.ofNat 64 (a + 32 * j) + 32#64 = c.buf + BitVec.ofNat 64 (a + 32 * (j + 1)) := by
      rw [BitVec.add_assoc, show (32#64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
        show ∀ x, x + 32 * j + 32 = x + 32 * (j + 1) from fun x => by omega]
    have e14 : c.strbuf + BitVec.ofNat 64 (dst + 32 * j) + 32#64 =
        c.strbuf + BitVec.ofNat 64 (dst + 32 * (j + 1)) := by
      rw [BitVec.add_assoc, show (32#64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
        show ∀ x, x + 32 * j + 32 = x + 32 * (j + 1) from fun x => by omega]
    simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128,
      ProofLib.State.readVReg128_writeReg64, ProofLib.State.readVReg128_setMem]
    simp (config := {decide := true}) only [↓reduceIte]
    rw [e13, e14, show 32 * j + 32 = 32 * (j + 1) by omega]
    have hlow' := low_iter (inBuf c) a len j _ hlow hj
    refine loop_tail base _ (BitVec.ofNat 64 (len - 32 * (j + 1))) [.x13, .x14, .x15] [0#5, 1#5, 2#5]
      sref ?_ (by simp) (by simp) ?_ ?_ ?_
    · refine KeepsV.trans hk ⟨by simp [hrun], by simp, ?_, ?_⟩
      · intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        obtain ⟨a13, a14, a15⟩ := hr
        simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem,
          ProofLib.State.readReg64_writeVReg128, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13,
          Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14]
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
        obtain ⟨a0, a1, a2⟩ := hi
        simp [ProofLib.State.readVReg128_writeVReg128, a0, a1, a2, Ne.symm a0, Ne.symm a1, Ne.symm a2]
    · rregs [h15]
    · intro h32 S' hpc' hk' hk0 h15'
      have hv : (BitVec.ofNat 64 (len - 32 * (j + 1))).toNat = len - 32 * (j + 1) := by
        simp only [BitVec.toNat_ofNat]; have := hwf.input_no_wrap
        have : (inBuf c).length = c.input.size + 64 := inBuf_length c hwf
        omega
      rw [hv] at h32
      refine ih (j + 1) S' (by omega) hpc' hk' (by omega) ?_ ?_ ?_ ?_
      · rw [hk0.2.2.1 _ (by simp)]; rregs []
      · rw [hk0.2.2.1 _ (by simp)]; rregs []
      · rw [h15']
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := hwf.size_lt_2GiB
        have : (inBuf c).length = c.input.size + 64 := inBuf_length c hwf
        omega
      · rw [hk0.2.2.2 _ (by simp)]
        simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128,
          ProofLib.State.readVReg128_setMem]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hlow'
    · intro h32 S' hpc' hk' hk0
      have hv : (BitVec.ofNat 64 (len - 32 * (j + 1))).toNat = len - 32 * (j + 1) := by
        simp only [BitVec.toNat_ofNat]; have := hwf.size_lt_2GiB
        have : (inBuf c).length = c.input.size + 64 := inBuf_length c hwf
        omega
      rw [hv] at h32
      refine hexit (j + 1) S' hpc' hk' (by omega) (by omega) ?_ ?_ ?_
      · rw [hk0.2.2.1 _ (by simp)]; rregs []
      · rw [hk0.2.2.1 _ (by simp)]; rregs []
      · rw [hk0.2.2.2 _ (by simp)]
        simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128,
          ProofLib.State.readVReg128_setMem]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hlow'

end SimdJson.Stage2