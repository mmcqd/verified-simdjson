import SimdJson.Proofs.Fb.Decodes
import SimdJson.Proofs.Stage2Big
import SimdJson.Proofs.NumRoutines.Push

/-!
# Exact fallback: the 2,048-byte frame, the prologue and the exits

`sp' = fp - 2048` (`Data.low`) is laid out as
* `[sp', +112)`: the saved `x9, x13, x19 … x30` (`fbSavedCells`);
* `[+112, +144)`: `neg`, `shift2`, `eb`, `exp2` (`fbSlotCells`); `[+144, +160)` unused;
* `N`, `D`, `T` at `+160`, `+512`, `+864` (44 words each);
* the digit bytes at `+1216` (784 bytes), then 48 unused bytes.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf)

set_option linter.literalFetch false

/-- The registers the routine saves, in slot order. -/
def fbSavedRegs : List Reg :=
  [.x9, .x13, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- The values of the saved registers in `s`, in slot order. -/
def fbSavedOf (s : State) (i : Nat) : BitVec 64 := s.readReg64 (fbSavedRegs.getD i .x30)

def fbSavedCells (a : BitVec 64) (f : Nat → BitVec 64) : SepProp :=
  (a ↦₆₄ f 0) ∗ ((a + 8#64) ↦₆₄ f 1) ∗ ((a + 16#64) ↦₆₄ f 2) ∗ ((a + 24#64) ↦₆₄ f 3) ∗
  ((a + 32#64) ↦₆₄ f 4) ∗ ((a + 40#64) ↦₆₄ f 5) ∗ ((a + 48#64) ↦₆₄ f 6) ∗
  ((a + 56#64) ↦₆₄ f 7) ∗ ((a + 64#64) ↦₆₄ f 8) ∗ ((a + 72#64) ↦₆₄ f 9) ∗
  ((a + 80#64) ↦₆₄ f 10) ∗ ((a + 88#64) ↦₆₄ f 11) ∗ ((a + 96#64) ↦₆₄ f 12) ∗
  ((a + 104#64) ↦₆₄ f 13)

def fbSlotCells (a : BitVec 64) (sc : Nat → BitVec 64) : SepProp :=
  ((a + 112#64) ↦₆₄ sc 0) ∗ ((a + 120#64) ↦₆₄ sc 1) ∗ ((a + 128#64) ↦₆₄ sc 2) ∗
  ((a + 136#64) ↦₆₄ sc 3)

/-- The registers hold the saved values `g`. -/
def FbRestored (t : State) (g : Nat → BitVec 64) : Prop :=
  t.readReg64 .x9 = g 0 ∧ t.readReg64 .x13 = g 1 ∧ t.readReg64 .x19 = g 2 ∧
  t.readReg64 .x20 = g 3 ∧ t.readReg64 .x21 = g 4 ∧ t.readReg64 .x22 = g 5 ∧
  t.readReg64 .x23 = g 6 ∧ t.readReg64 .x24 = g 7 ∧ t.readReg64 .x25 = g 8 ∧
  t.readReg64 .x26 = g 9 ∧ t.readReg64 .x27 = g 10 ∧ t.readReg64 .x28 = g 11 ∧
  t.readReg64 .x29 = g 12 ∧ t.readReg64 .x30 = g 13

/-- `0x2174`: `sub sp, sp, #2048` and the seven `stp`. -/
theorem fb_prologue {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (f : Nat → BitVec 64) (H : SepProp)
    (hpc : s.pc = base + 0x2174#64) (hrun : s.status = .Running) (hsp : s.sp = a + 2048#64)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t, t.pc = base + 0x2194#64 → t.status = .Running → t.sp = a →
      (∀ r : Reg, r ≠ .sp → t.readReg64 r = s.readReg64 r) →
      (∀ i, t.readVReg128 i = s.readVReg128 i) →
      SepWP (stage2WordsProgram base) tpc t (fbSavedCells a (fbSavedOf s) ∗ H) post) :
    SepWP (stage2WordsProgram base) tpc s (fbSavedCells a f ∗ H) post := by
  have hf0 := stage2_fetch base fb_decode_0x2174
  have hf1 := stage2_fetch base fb_decode_0x2178
  have hf2 := stage2_fetch base fb_decode_0x217c
  have hf3 := stage2_fetch base fb_decode_0x2180
  have hf4 := stage2_fetch base fb_decode_0x2184
  have hf5 := stage2_fetch base fb_decode_0x2188
  have hf6 := stage2_fetch base fb_decode_0x218c
  have hf7 := stage2_fetch base fb_decode_0x2190
  generalize stage2WordsProgram base = prog at *
  unfold fbSavedCells
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  exact k _ (by simp) (by simp [hrun]) (by simp [hsp]) (fun r hr => by regs_simp []; simp [hr])
    (fun i => by simp)

/-- `0x2570` (`.Lfb_emit`): the two tape words, the restores, `add sp`, `ret`. -/
theorem fb_emit_ret {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a a4 v w0 w1 : BitVec 64) (g : Nat → BitVec 64) (H : SepProp)
    (hpc : s.pc = base + 0x2570#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64) (h4 : s.readReg64 .x4 = a4) (h14 : s.readReg64 .x14 = v)
    (k : ∀ t, t.pc = g 13 → t.status = .Running → t.sp = a + 2048#64 →
      (∀ r : Reg, r ∉ [Reg.x4, .x10, .x9, .x13, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26,
        .x27, .x28, .x29, .x30, .sp] → t.readReg64 r = s.readReg64 r) →
      t.readReg64 .x4 = a4 + 16#64 → FbRestored t g →
      (∀ i, t.readVReg128 i = s.readVReg128 i) →
      SepWP (stage2WordsProgram base) tpc t
        ((a4 ↦₆₄ 0x6400000000000000#64) ∗ ((a4 + 8#64) ↦₆₄ v) ∗ fbSavedCells a g ∗ H) post) :
    SepWP (stage2WordsProgram base) tpc s
      ((a4 ↦₆₄ w0) ∗ ((a4 + 8#64) ↦₆₄ w1) ∗ fbSavedCells a g ∗ H) post := by
  have hf0 := stage2_fetch base fb_decode_0x2570
  have hf1 := stage2_fetch base fb_decode_0x2574
  have hf2 := stage2_fetch base fb_decode_0x2578
  have hf3 := stage2_fetch base fb_decode_0x257c
  have hf4 := stage2_fetch base fb_decode_0x2580
  have hf5 := stage2_fetch base fb_decode_0x2584
  have hf6 := stage2_fetch base fb_decode_0x2588
  have hf7 := stage2_fetch base fb_decode_0x258c
  have hf8 := stage2_fetch base fb_decode_0x2590
  have hf9 := stage2_fetch base fb_decode_0x2594
  have hf10 := stage2_fetch base fb_decode_0x2598
  generalize stage2WordsProgram base = prog at *
  unfold fbSavedCells at k ⊢
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wp_step
  refine k _ (by simp) (by simp [hrun]) (by simp [hsp]) ?_ (by regs_simp [h4])
    (by unfold FbRestored; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      regs_simp []) (fun i => by simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a4', a10, a9, a13, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, asp⟩ := hr
  regs_simp []
  simp [a4', a10, a9, a13, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, asp]

/-- `0x25a8` (`.Lfb_fail`): the restores, `add sp`, `b .Lfail`. -/
theorem fb_fail_restore {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (g : Nat → BitVec 64) (H : SepProp)
    (hpc : s.pc = base + 0x25a8#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t, t.pc = base + 0x19d4#64 → t.status = .Running → t.sp = a + 2048#64 →
      (∀ r : Reg, r ∉ [Reg.x9, .x13, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26,
        .x27, .x28, .x29, .x30, .sp] → t.readReg64 r = s.readReg64 r) →
      FbRestored t g → (∀ i, t.readVReg128 i = s.readVReg128 i) →
      SepWP (stage2WordsProgram base) tpc t (fbSavedCells a g ∗ H) post) :
    SepWP (stage2WordsProgram base) tpc s (fbSavedCells a g ∗ H) post := by
  have hf2 := stage2_fetch base fb_decode_0x25a8
  have hf3 := stage2_fetch base fb_decode_0x25ac
  have hf4 := stage2_fetch base fb_decode_0x25b0
  have hf5 := stage2_fetch base fb_decode_0x25b4
  have hf6 := stage2_fetch base fb_decode_0x25b8
  have hf7 := stage2_fetch base fb_decode_0x25bc
  have hf8 := stage2_fetch base fb_decode_0x25c0
  have hf9 := stage2_fetch base fb_decode_0x25c4
  have hf10 := stage2_fetch base fb_decode_0x25c8
  generalize stage2WordsProgram base = prog at *
  unfold fbSavedCells at k ⊢
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  refine k _ (by simp) (by simp [hrun]) (by simp [hsp]) ?_
    (by unfold FbRestored; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      regs_simp []) (fun i => by simp)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨a9, a13, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, asp⟩ := hr
  regs_simp []
  simp [a9, a13, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, asp]

/-- `0x259c` (`.Lfb_ret_zero`): `x14 = neg << 63`, then `b .Lfb_emit`. -/
theorem fb_ret_zero {tpc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (s : State) (a : BitVec 64) (sc : Nat → BitVec 64) (H : SepProp)
    (hpc : s.pc = base + 0x259c#64) (hrun : s.status = .Running) (hsp : s.sp = a)
    (halign : a &&& 0xf#64 = 0#64)
    (k : ∀ t, t.pc = base + 0x2570#64 → t.status = .Running → t.sp = a →
      (∀ r : Reg, r ≠ .x14 → t.readReg64 r = s.readReg64 r) →
      t.readReg64 .x14 = sc 0 <<< 63 → (∀ i, t.readVReg128 i = s.readVReg128 i) →
      SepWP (stage2WordsProgram base) tpc t (fbSlotCells a sc ∗ H) post) :
    SepWP (stage2WordsProgram base) tpc s (fbSlotCells a sc ∗ H) post := by
  have hf0 := stage2_fetch base fb_decode_0x259c
  have hf1 := stage2_fetch base fb_decode_0x25a0
  have hf2 := stage2_fetch base fb_decode_0x25a4
  generalize stage2WordsProgram base = prog at *
  unfold fbSlotCells at k ⊢
  have ha : (a &&& 15#64 == 0#64) = true := by simp [halign]
  wp_step; wp_step; wp_step
  refine k _ (by simp) (by simp [hrun]) (by simp [hsp]) ?_ ?_ (fun i => by simp)
  · intro r hr; regs_simp []; simp [hr]
  · regs_simp []

/-! ## The frame as bytes -/

def FbFrame (a : BitVec 64) (f sc : Nat → BitVec 64) (g1 : List (BitVec 8))
    (N D T : Nat → BitVec 64) (dg g2 : List (BitVec 8)) : SepProp :=
  fbSavedCells a f ∗ fbSlotCells a sc ∗ ((a + 144#64) ↦ₛ g1) ∗ u64Buf (a + 160#64) 44 N ∗
  u64Buf (a + 512#64) 44 D ∗ u64Buf (a + 864#64) 44 T ∗ ((a + 1216#64) ↦ₛ dg) ∗
  ((a + 2000#64) ↦ₛ g2)

def fbLow (f sc : Nat → BitVec 64) (g1 : List (BitVec 8)) (N D T : Nat → BitVec 64)
    (dg g2 : List (BitVec 8)) : List (BitVec 8) :=
  u64Bytes 14 f ++ (u64Bytes 4 sc ++ (g1 ++ (u64Bytes 44 N ++ (u64Bytes 44 D ++
    (u64Bytes 44 T ++ (dg ++ g2))))))

theorem fbLow_length (f sc : Nat → BitVec 64) (g1 : List (BitVec 8)) (N D T : Nat → BitVec 64)
    (dg g2 : List (BitVec 8)) (h1 : g1.length = 16) (h2 : dg.length = 784)
    (h3 : g2.length = 48) : (fbLow f sc g1 N D T dg g2).length = 2048 := by
  simp [fbLow, h1, h2, h3]

theorem fbSavedCells_eq (a : BitVec 64) (f : Nat → BitVec 64) :
    fbSavedCells a f = u64Buf a 14 f := by
  simp only [u64Buf, fbSavedCells, sepConj_emp]
  simp only [BitVec.add_assoc]
  rfl

theorem fbSlotCells_eq (a : BitVec 64) (f : Nat → BitVec 64) :
    fbSlotCells a f = u64Buf (a + 112#64) 4 f := by
  simp only [u64Buf, fbSlotCells, sepConj_emp]
  simp only [BitVec.add_assoc]
  rfl

theorem fb_app (b b' : BitVec 64) (xs ys : List (BitVec 8)) (n : Nat) (h : xs.length = n)
    (hb : b + BitVec.ofNat 64 n = b') : (b ↦ₛ (xs ++ ys)) = (b ↦ₛ xs) ∗ (b' ↦ₛ ys) := by
  rw [pointsToBytes_append, h, hb]

theorem fbFrame_eq (a : BitVec 64) (f sc : Nat → BitVec 64) (g1 : List (BitVec 8))
    (N D T : Nat → BitVec 64) (dg g2 : List (BitVec 8)) (h1 : g1.length = 16)
    (h2 : dg.length = 784) :
    (a ↦ₛ fbLow f sc g1 N D T dg g2) = FbFrame a f sc g1 N D T dg g2 := by
  unfold fbLow FbFrame
  rw [fb_app a (a + 112#64) _ _ 112 (by simp) (by bv_omega),
    fb_app (a + 112#64) (a + 144#64) _ _ 32 (by simp) (by bv_omega),
    fb_app (a + 144#64) (a + 160#64) _ _ 16 h1 (by bv_omega),
    fb_app (a + 160#64) (a + 512#64) _ _ 352 (by simp) (by bv_omega),
    fb_app (a + 512#64) (a + 864#64) _ _ 352 (by simp) (by bv_omega),
    fb_app (a + 864#64) (a + 1216#64) _ _ 352 (by simp) (by bv_omega),
    fb_app (a + 1216#64) (a + 2000#64) _ _ 784 h2 (by bv_omega),
    ← u64Buf_eq_bytes, ← u64Buf_eq_bytes, ← u64Buf_eq_bytes, ← u64Buf_eq_bytes,
    ← u64Buf_eq_bytes, fbSavedCells_eq, fbSlotCells_eq]

theorem fb_bytes_words : ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 8 * n →
    ∃ f : Nat → BitVec 64, u64Bytes n f = bs := by
  intro n
  induction n with
  | zero => intro bs h; exact ⟨fun _ => 0#64, by simp at h; simp [h, u64Bytes]⟩
  | succ n ih =>
    intro bs h
    obtain ⟨v, hv⟩ := exists_unpack64_of_length_8 (bs := bs.take 8) (by simp [h]; omega)
    obtain ⟨g, hg⟩ := ih (bs.drop 8) (by simp [h]; omega)
    refine ⟨fun i => if i = 0 then v else g (i - 1), ?_⟩
    rw [u64Bytes_succ]
    simp only [ite_true, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [hg, ← hv, List.take_append_drop]

theorem fb_split_low (low : List (BitVec 8)) (h : low.length = 2048) :
    ∃ (f sc : Nat → BitVec 64) (g1 : List (BitVec 8)) (N D T : Nat → BitVec 64)
      (dg g2 : List (BitVec 8)), g1.length = 16 ∧ dg.length = 784 ∧ g2.length = 48 ∧
      low = fbLow f sc g1 N D T dg g2 := by
  obtain ⟨f, hf⟩ := fb_bytes_words 14 (low.take 112) (by simp [h])
  have r1 : (low.drop 112).length = 1936 := by simp [h]
  obtain ⟨sc, hsc⟩ := fb_bytes_words 4 ((low.drop 112).take 32) (by simp [h] <;> omega)
  have r2 : ((low.drop 112).drop 32).length = 1904 := by simp [h] <;> omega
  have r3 : (((low.drop 112).drop 32).drop 16).length = 1888 := by simp [h] <;> omega
  obtain ⟨N, hN⟩ := fb_bytes_words 44 ((((low.drop 112).drop 32).drop 16).take 352) (by simp [h] <;> omega)
  have r4 : ((((low.drop 112).drop 32).drop 16).drop 352).length = 1536 := by simp [h] <;> omega
  obtain ⟨D, hD⟩ := fb_bytes_words 44 (((((low.drop 112).drop 32).drop 16).drop 352).take 352)
    (by simp [h] <;> omega)
  have r5 : (((((low.drop 112).drop 32).drop 16).drop 352).drop 352).length = 1184 := by
    simp [h] <;> omega
  obtain ⟨T, hT⟩ := fb_bytes_words 44
    ((((((low.drop 112).drop 32).drop 16).drop 352).drop 352).take 352) (by simp [h] <;> omega)
  have r6 : ((((((low.drop 112).drop 32).drop 16).drop 352).drop 352).drop 352).length = 832 := by
    simp [h] <;> omega
  refine ⟨f, sc, ((low.drop 112).drop 32).take 16, N, D, T,
    (((((((low.drop 112).drop 32).drop 16).drop 352).drop 352).drop 352).take 784),
    (((((((low.drop 112).drop 32).drop 16).drop 352).drop 352).drop 352).drop 784),
    by simp [h] <;> omega, by simp [h] <;> omega, by simp [h] <;> omega, ?_⟩
  unfold fbLow
  rw [hf, hsc, hN, hD, hT]
  simp only [List.take_append_drop]

end SimdJson.Stage2
