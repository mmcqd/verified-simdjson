import SimdJson.Proofs.StringLoop.Find
import SimdJson.Proofs.StringSlow.LongParts

/-!
# The escape loop: the 32-byte block loop of `.Lu_seg`

```
1:  ldp  q0, q1, [x2], #32       // 0x1a38
    stp  q0, q1, [x3], #32
    subs x10, x10, #32
    b.ls 7f                      // last block: to 0x1a54
    umin v25.16b, v25.16b, v0.16b
    umin v25.16b, v25.16b, v1.16b
    b    1b
```
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

local macro "rregs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    ProofLib.State.readReg64_writeVReg128, Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false,
    false_or, or_self, $ts,*])


theorem sl_kv_w {ws : List Reg} {vs : List (BitVec 5)} {s t : State} {n : BitVec 5} {v : BitVec 64}
    (h : KeepsV ws vs s t) (hr : Reg.gpr n ∈ ws) : KeepsV ws vs s (t.writeReg64 (Reg.gpr n) v) := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun r' hr' => ?_, fun i hi => by
    simp [ProofLib.State.readVReg128_writeReg64, h.2.2.2 i hi]⟩
  have : r' ≠ Reg.gpr n := by intro e; subst e; exact hr' hr
  rw [Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]; exact h.2.2.1 r' hr'

theorem sl_kv_v {ws : List Reg} {vs : List (BitVec 5)} {s t : State} {k : BitVec 5} {v : BitVec 128}
    (h : KeepsV ws vs s t) (hk : k ∈ vs) : KeepsV ws vs s (t.writeVReg128 k v) := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun r hr => by
    simp [ProofLib.State.readReg64_writeVReg128, h.2.2.1 r hr], fun i hi => ?_⟩
  have : i ≠ k := by intro e; subst e; exact hi hk
  simp [ProofLib.State.readVReg128_writeVReg128, this, h.2.2.2 i hi]

theorem sl_kv_ps {ws : List Reg} {vs : List (BitVec 5)} {s t : State} {ps : PState}
    (h : KeepsV ws vs s t) : KeepsV ws vs s (t.setPState ps) :=
  ⟨by simp [h.1], by simp [h.2.1], fun r hr => by simp [h.2.2.1 r hr], fun i hi => by simp [h.2.2.2 i hi]⟩

theorem sl_kv_pc {ws : List Reg} {vs : List (BitVec 5)} {s t : State} {pc : BitVec 64}
    (h : KeepsV ws vs s t) : KeepsV ws vs s (t.setPC pc) :=
  ⟨by simp [h.1], by simp [h.2.1], fun r hr => by simp [h.2.2.1 r hr], fun i hi => by simp [h.2.2.2 i hi]⟩

theorem sl_kv_mem {ws : List Reg} {vs : List (BitVec 5)} {s t : State} {m : Memory}
    (h : KeepsV ws vs s t) : KeepsV ws vs s (t.setMem m) :=
  ⟨by simp [h.1], by simp [h.2.1], fun r hr => by simp [h.2.2.1 r hr], fun i hi => by
    simp [ProofLib.State.readVReg128_setMem, h.2.2.2 i hi]⟩

/-- `KeepsV ws vs s (t.writeReg64 … .writeVReg128 … .setPC …)` from `KeepsV ws vs s t`. -/
macro "sl_keepsv" h:term : tactic =>
  `(tactic| (repeat (first | exact $h | with_reducible refine sl_kv_pc ?_ |
      with_reducible refine sl_kv_ps ?_ | with_reducible refine sl_kv_mem ?_ |
      with_reducible refine sl_kv_w ?_ (by simp) | with_reducible refine sl_kv_v ?_ (by decide))))

theorem sl_kv_comp {ws ws1 ws2 : List Reg} {vs vs1 vs2 : List (BitVec 5)} {s t u : State}
    (h1 : KeepsV ws1 vs1 s t) (h2 : KeepsV ws2 vs2 t u)
    (s1 : ∀ r, r ∈ ws1 → r ∈ ws) (s2 : ∀ r, r ∈ ws2 → r ∈ ws)
    (t1 : ∀ i, i ∈ vs1 → i ∈ vs) (t2 : ∀ i, i ∈ vs2 → i ∈ vs) : KeepsV ws vs s u :=
  ⟨h2.1, h2.2.1.trans h1.2.1, fun r hr => (h2.2.2.1 r (fun h => hr (s2 r h))).trans
    (h1.2.2.1 r (fun h => hr (s1 r h))), fun i hi => (h2.2.2.2 i (fun h => hi (t2 i h))).trans
    (h1.2.2.2 i (fun h => hi (t1 i h)))⟩

theorem sl_kv_of_k {ws : List Reg} {vs : List (BitVec 5)} {s t : State} (h : Keeps ws s t) :
    KeepsV ws vs s t := ⟨h.1, h.2.1, h.2.2.1, fun i _ => h.2.2.2 i⟩

theorem sl_kv_refl {ws : List Reg} {vs : List (BitVec 5)} {s : State} (h : s.status = .Running) :
    KeepsV ws vs s s := ⟨h, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem sl_low_iter (ib : List (BitVec 8)) (a len j : Nat) (v : BitVec 128) (L0 : Prop)
    (hv : Low v ↔ L0 ∨ CtrlIn ib a len (fun t => t < 32 * j)) (hj : 32 * (j + 1) < len) :
    Low (umin16 (umin16 v (vec16 ib (a + 32 * j))) (vec16 ib (a + 32 * j + 16))) ↔
      L0 ∨ CtrlIn ib a len (fun t => t < 32 * (j + 1)) := by
  rw [low_umin16, low_umin16, low_vec16, low_vec16, hv]
  unfold CtrlIn
  constructor
  · rintro (((h | ⟨t, h1, h2, h3⟩) | ⟨u, hu, h⟩) | ⟨u, hu, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨t, h1, by omega, h3⟩
    · exact Or.inr ⟨32 * j + u, by omega, by omega, by rw [← Nat.add_assoc]; exact h⟩
    · exact Or.inr ⟨32 * j + 16 + u, by omega, by omega, by
        rw [show a + (32 * j + 16 + u) = a + 32 * j + 16 + u by omega]; exact h⟩
  · rintro (h | ⟨t, h1, h2, h3⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · by_cases ht : t < 32 * j
      · exact Or.inl (Or.inl (Or.inr ⟨t, h1, ht, h3⟩))
      · by_cases ht2 : t < 32 * j + 16
        · exact Or.inl (Or.inr ⟨t - 32 * j, by omega, by
            rw [show a + 32 * j + (t - 32 * j) = a + t by omega]; exact h3⟩)
        · exact Or.inr ⟨t - 32 * j - 16, by omega, by
            rw [show a + 32 * j + 16 + (t - 32 * j - 16) = a + t by omega]; exact h3⟩

/-- **The block loop of `.Lu_seg`**, from iteration `j`: hands the state at `0x1a54` (after the
    last block `j'`, stored but not yet folded into `v25`) to `hexit`. -/
theorem sl_copy_loop (base : BitVec 64) (c : Call) (entry : State) (r : Option (Array UInt64 × Array UInt8))
    (hwf : c.WellFormed) (a len dst : Nat) (D : Data) (sref : State) (L0 : Prop)
    (hin : a + len + 32 ≤ (inBuf c).length) (hroom : dst + len + 32 ≤ D.str.length)
    (hexit : ∀ (j' : Nat) (st : State), st.pc = base + 0x1a54#64 →
      KeepsV [.x2, .x3, .x10] [0#5, 1#5, 25#5] sref st →
      32 * j' < len → len ≤ 32 * j' + 32 →
      st.readReg64 .x10 = BitVec.ofNat 64 (len - 32 * j') - 32#64 →
      st.readVReg128 0#5 = vec16 (inBuf c) (a + 32 * j') →
      st.readVReg128 1#5 = vec16 (inBuf c) (a + 32 * j' + 16) →
      (Low (st.readVReg128 25#5) ↔ L0 ∨ CtrlIn (inBuf c) a len (fun t => t < 32 * j')) →
      Run base c entry r st
        (LiveMemory base c entry { D with str := blit D.str (inBuf c) dst a (32 * j' + 32) })) :
    ∀ (n j : Nat) (st : State), len ≤ 32 * (j + n) →
      st.pc = base + 0x1a38#64 →
      KeepsV [.x2, .x3, .x10] [0#5, 1#5, 25#5] sref st →
      32 * j < len →
      st.readReg64 .x2 = c.buf + BitVec.ofNat 64 (a + 32 * j) →
      st.readReg64 .x3 = c.strbuf + BitVec.ofNat 64 (dst + 32 * j) →
      st.readReg64 .x10 = BitVec.ofNat 64 (len - 32 * j) →
      (Low (st.readVReg128 25#5) ↔ L0 ∨ CtrlIn (inBuf c) a len (fun t => t < 32 * j)) →
      Run base c entry r st
        (LiveMemory base c entry { D with str := blit D.str (inBuf c) dst a (32 * j) }) := by
  intro n
  induction n with
  | zero => intro j st hn _ _ hj; omega
  | succ n ih =>
    intro j st hn hpc hk hj h2 h3 h10 hlow
    unfold Run
    have hrun : st.status = .Running := hk.1
    have hf0 := stage2_fetch base stage2_decode_0x1a38
    have hf1 := stage2_fetch base stage2_decode_0x1a3c
    have hf2 := stage2_fetch base stage2_decode_0x1a40
    have hf3 := stage2_fetch base stage2_decode_0x1a44
    have hf4 := stage2_fetch base stage2_decode_0x1a48
    have hf5 := stage2_fetch base stage2_decode_0x1a4c
    have hf6 := stage2_fetch base stage2_decode_0x1a50
    have hsz := hwf.size_lt_2GiB
    have hib : (inBuf c).length = c.input.size + 64 := inBuf_length c hwf
    refine step_ldpQ_in (wb := some (.gpr 2#5, c.buf + BitVec.ofNat 64 (a + 32 * j) + 32#64))
      base c entry _ (a + 32 * j) hpc hrun hf0 rfl (by simp [evalAddrMode, h2]) (by omega) ?_
    refine step_stpQ_str (wb := some (.gpr 3#5, c.strbuf + BitVec.ofNat 64 (dst + 32 * j) + 32#64))
      base c entry _ (dst + 32 * j) (by simp) (by simp [hrun]) hf1 rfl
      (by simp [evalAddrMode, applyWriteback, h3]) (by simp [blit_length]; omega) ?_
    intro m
    simp only [applyWriteback, ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128,
      ProofLib.State.readVReg128_writeReg64]
    simp (config := {decide := true}) only [↓reduceIte]
    rw [write32B_blit _ _ _ _ _ (by omega)]
    have h10' : st.readReg64 (Reg.gpr 10#5) = BitVec.ofNat 64 (len - 32 * j) := h10
    clear h2 h3 h10 hf0 hf1
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    wp_step
    have hule : (BitVec.ofNat 64 (len - 32 * j)).ule 32#64 = true ↔ len - 32 * j ≤ 32 := by
      simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hKs : ∀ (ps : PState) (pc : BitVec 64), KeepsV [.x2, .x3, .x10] [0#5, 1#5, 25#5] sref
        ((((((((st.writeReg64 (Reg.gpr 2#5) (c.buf + (BitVec.ofNat 64 (a + 32 * j) + 32#64))).writeVReg128 (0#5)
          (vec16 (inBuf c) (a + 32 * j))).writeVReg128 (1#5) (vec16 (inBuf c) (a + 32 * j + 16))).writeReg64
          (Reg.gpr 3#5) (c.strbuf + (BitVec.ofNat 64 (dst + 32 * j) + 32#64))).writeReg64
          (Reg.gpr 10#5) (BitVec.ofNat 64 (len - 32 * j) - 32#64)).setPState ps).setPC pc).setMem m) := by
      intro ps pc; sl_keepsv hk
    by_cases hc : len - 32 * j ≤ 32
    · rw [if_pos (hule.2 hc)]
      refine hexit j _ (by simp) (hKs _ _) hj (by omega) (by rregs []) ?_ ?_ ?_
      · simp [ProofLib.State.readVReg128_writeVReg128, ProofLib.State.readVReg128_setMem]
      · simp [ProofLib.State.readVReg128_writeVReg128, ProofLib.State.readVReg128_setMem]
      · simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128,
          ProofLib.State.readVReg128_setMem, ProofLib.State.readVReg128_writeReg64,
          ProofLib.State.readVReg128_setPState]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hlow
    · rw [if_neg (fun h => hc (hule.1 h))]
      have hlow' := sl_low_iter (inBuf c) a len j _ L0 hlow (by omega)
      refine step_umin16 (by simp) (by simp [hrun]) hf4 rfl ?_
      refine step_umin16 (by simp) (by simp [hrun]) hf5 rfl ?_
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      wp_step
      have e2 : c.buf + (BitVec.ofNat 64 (a + 32 * j) + 32#64) = c.buf + BitVec.ofNat 64 (a + 32 * (j + 1)) := by
        rw [show (32#64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
          show a + 32 * j + 32 = a + 32 * (j + 1) by omega]
      have e3 : c.strbuf + (BitVec.ofNat 64 (dst + 32 * j) + 32#64) =
          c.strbuf + BitVec.ofNat 64 (dst + 32 * (j + 1)) := by
        rw [show (32#64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add,
          show dst + 32 * j + 32 = dst + 32 * (j + 1) by omega]
      have e10 : BitVec.ofNat 64 (len - 32 * j) - 32#64 = BitVec.ofNat 64 (len - 32 * (j + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [show 32 * j + 32 = 32 * (j + 1) by omega]
      refine ih (j + 1) _ (by omega) (by simp) ?_ (by omega) ?_ ?_ ?_ ?_
      · sl_keepsv hKs (PState.mk false false false false) (base + 0#64)
      · rregs [e2]
      · rregs [e3]
      · rregs [e10]
      · simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128,
          ProofLib.State.readVReg128_setMem, ProofLib.State.readVReg128_writeReg64,
          ProofLib.State.readVReg128_setPState]
        simp (config := {decide := true}) only [↓reduceIte]
        exact hlow'

end SimdJson.Stage2
