import SimdJson.Proofs.NumGeneric.Basic

/-!
# `.Lnum_generic`: prologue and the restoring epilogues
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- `0x1eb4`: `sub sp, sp, #64; stp x19, x20, [sp]; stp x21, x22, [sp, #16];
    stp x23, x30, [sp, #32]`. -/
theorem ng_gen_prologue {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a w0 w1 w2 w3 w4 w5 : BitVec 64) (H : SepProp)
    (hpc : s.pc = base + 0x1eb4#64) (hrun : s.status = .Running) (hsp : s.sp = a + 64#64)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t, t.pc = base + 0x1ec4#64 → t.status = .Running → t.sp = a →
      (∀ r : Reg, r ≠ .sp → t.readReg64 r = s.readReg64 r) → (∀ i, t.readVReg128 i = s.readVReg128 i) →
      SepWP (stage2WordsProgram base) tpc t
        (ng_genCells a (s.readReg64 .x19) (s.readReg64 .x20) (s.readReg64 .x21)
          (s.readReg64 .x22) (s.readReg64 .x23) (s.readReg64 .x30) ∗ H) post) :
    SepWP (stage2WordsProgram base) tpc s (ng_genCells a w0 w1 w2 w3 w4 w5 ∗ H) post := by
  have hf0 := stage2_fetch base numr_decode_0x1eb4
  have hf1 := stage2_fetch base numr_decode_0x1eb8
  have hf2 := stage2_fetch base numr_decode_0x1ebc
  have hf3 := stage2_fetch base numr_decode_0x1ec0
  generalize stage2WordsProgram base = prog at *
  unfold ng_genCells
  wp_step; wp_step; wp_step; wp_step
  exact k _ (by simp) (by simp [hrun]) (by simp) (fun r hr => by regs_simp []; simp [hr])
    (fun i => by simp)

/-- `0x2114`: the frame restored, then `b .Leisel_lemire_fast`. -/
theorem ng_gen_epi_el {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a w0 w1 w2 w3 w4 w5 : BitVec 64) (H : SepProp)
    (hpc : s.pc = base + 0x2114#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t, t.pc = base + 0x1d60#64 → t.status = .Running → t.sp = a + 64#64 →
      (∀ r : Reg, r ∉ [Reg.x19, .x20, .x21, .x22, .x23, .x30, .sp] →
        t.readReg64 r = s.readReg64 r) →
      t.readReg64 .x19 = w0 → t.readReg64 .x20 = w1 → t.readReg64 .x21 = w2 →
      t.readReg64 .x22 = w3 → t.readReg64 .x23 = w4 → t.readReg64 .x30 = w5 →
      (∀ i, t.readVReg128 i = s.readVReg128 i) →
      SepWP (stage2WordsProgram base) tpc t (ng_genCells a w0 w1 w2 w3 w4 w5 ∗ H) post) :
    SepWP (stage2WordsProgram base) tpc s (ng_genCells a w0 w1 w2 w3 w4 w5 ∗ H) post := by
  have hf0 := stage2_fetch base numr_decode_0x2114
  have hf1 := stage2_fetch base numr_decode_0x2118
  have hf2 := stage2_fetch base numr_decode_0x211c
  have hf3 := stage2_fetch base numr_decode_0x2120
  have hf4 := stage2_fetch base numr_decode_0x2124
  generalize stage2WordsProgram base = prog at *
  unfold ng_genCells at k ⊢
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step; wp_step; wp_step; wp_step; wp_step
  refine k _ (by simp) (by simp [hrun]) (by simp [hsp]) ?_ (by regs_simp []) (by regs_simp [])
    (by regs_simp []) (by regs_simp []) (by regs_simp []) (by regs_simp []) (fun i => by simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a19, a20, a21, a22, a23, a30, asp⟩ := hr
  regs_simp []
  simp [a19, a20, a21, a22, a23, a30, asp]

/-- `0x2138`: the frame restored, then `b .Lfloat_exact_fallback`. -/
theorem ng_gen_epi_fb {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a w0 w1 w2 w3 w4 w5 : BitVec 64) (H : SepProp)
    (hpc : s.pc = base + 0x2138#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t, t.pc = base + 0x2174#64 → t.status = .Running → t.sp = a + 64#64 →
      (∀ r : Reg, r ∉ [Reg.x19, .x20, .x21, .x22, .x23, .x30, .sp] →
        t.readReg64 r = s.readReg64 r) →
      t.readReg64 .x19 = w0 → t.readReg64 .x20 = w1 → t.readReg64 .x21 = w2 →
      t.readReg64 .x22 = w3 → t.readReg64 .x23 = w4 → t.readReg64 .x30 = w5 →
      (∀ i, t.readVReg128 i = s.readVReg128 i) →
      SepWP (stage2WordsProgram base) tpc t (ng_genCells a w0 w1 w2 w3 w4 w5 ∗ H) post) :
    SepWP (stage2WordsProgram base) tpc s (ng_genCells a w0 w1 w2 w3 w4 w5 ∗ H) post := by
  have hf0 := stage2_fetch base numr_decode_0x2138
  have hf1 := stage2_fetch base numr_decode_0x213c
  have hf2 := stage2_fetch base numr_decode_0x2140
  have hf3 := stage2_fetch base numr_decode_0x2144
  have hf4 := stage2_fetch base numr_decode_0x2148
  generalize stage2WordsProgram base = prog at *
  unfold ng_genCells at k ⊢
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step; wp_step; wp_step; wp_step; wp_step
  refine k _ (by simp) (by simp [hrun]) (by simp [hsp]) ?_ (by regs_simp []) (by regs_simp [])
    (by regs_simp []) (by regs_simp []) (by regs_simp []) (by regs_simp []) (fun i => by simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a19, a20, a21, a22, a23, a30, asp⟩ := hr
  regs_simp []
  simp [a19, a20, a21, a22, a23, a30, asp]

/-- `0x214c`: `.Lng_ret`: the frame restored, then `ret`. -/
theorem ng_gen_epi_ret {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a w0 w1 w2 w3 w4 w5 : BitVec 64) (H : SepProp)
    (hpc : s.pc = base + 0x214c#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t, t.pc = w5 → t.status = .Running → t.sp = a + 64#64 →
      (∀ r : Reg, r ∉ [Reg.x19, .x20, .x21, .x22, .x23, .x30, .sp] →
        t.readReg64 r = s.readReg64 r) →
      t.readReg64 .x19 = w0 → t.readReg64 .x20 = w1 → t.readReg64 .x21 = w2 →
      t.readReg64 .x22 = w3 → t.readReg64 .x23 = w4 → t.readReg64 .x30 = w5 →
      (∀ i, t.readVReg128 i = s.readVReg128 i) →
      SepWP (stage2WordsProgram base) tpc t (ng_genCells a w0 w1 w2 w3 w4 w5 ∗ H) post) :
    SepWP (stage2WordsProgram base) tpc s (ng_genCells a w0 w1 w2 w3 w4 w5 ∗ H) post := by
  have hf0 := stage2_fetch base numr_decode_0x214c
  have hf1 := stage2_fetch base numr_decode_0x2150
  have hf2 := stage2_fetch base numr_decode_0x2154
  have hf3 := stage2_fetch base numr_decode_0x2158
  have hf4 := stage2_fetch base numr_decode_0x215c
  generalize stage2WordsProgram base = prog at *
  unfold ng_genCells at k ⊢
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step; wp_step; wp_step; wp_step; wp_step
  refine k _ (by simp) (by simp [hrun]) (by simp [hsp]) ?_ (by regs_simp []) (by regs_simp [])
    (by regs_simp []) (by regs_simp []) (by regs_simp []) (by regs_simp []) (fun i => by simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a19, a20, a21, a22, a23, a30, asp⟩ := hr
  regs_simp []
  simp [a19, a20, a21, a22, a23, a30, asp]

/-- `0x2160`: `.Lng_fail`: the frame restored, then `b .Lfail`. -/
theorem ng_gen_epi_fail {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a w0 w1 w2 w3 w4 w5 : BitVec 64) (H : SepProp)
    (hpc : s.pc = base + 0x2160#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t, t.pc = base + 0x19d4#64 → t.status = .Running → t.sp = a + 64#64 →
      (∀ r : Reg, r ∉ [Reg.x19, .x20, .x21, .x22, .x23, .x30, .sp] →
        t.readReg64 r = s.readReg64 r) →
      t.readReg64 .x19 = w0 → t.readReg64 .x20 = w1 → t.readReg64 .x21 = w2 →
      t.readReg64 .x22 = w3 → t.readReg64 .x23 = w4 → t.readReg64 .x30 = w5 →
      (∀ i, t.readVReg128 i = s.readVReg128 i) →
      SepWP (stage2WordsProgram base) tpc t (ng_genCells a w0 w1 w2 w3 w4 w5 ∗ H) post) :
    SepWP (stage2WordsProgram base) tpc s (ng_genCells a w0 w1 w2 w3 w4 w5 ∗ H) post := by
  have hf0 := stage2_fetch base numr_decode_0x2160
  have hf1 := stage2_fetch base numr_decode_0x2164
  have hf2 := stage2_fetch base numr_decode_0x2168
  have hf3 := stage2_fetch base numr_decode_0x216c
  have hf4 := stage2_fetch base numr_decode_0x2170
  generalize stage2WordsProgram base = prog at *
  unfold ng_genCells at k ⊢
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step; wp_step; wp_step; wp_step; wp_step
  refine k _ (by simp) (by simp [hrun]) (by simp [hsp]) ?_ (by regs_simp []) (by regs_simp [])
    (by regs_simp []) (by regs_simp []) (by regs_simp []) (by regs_simp []) (fun i => by simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a19, a20, a21, a22, a23, a30, asp⟩ := hr
  regs_simp []
  simp [a19, a20, a21, a22, a23, a30, asp]

end SimdJson.Stage2
