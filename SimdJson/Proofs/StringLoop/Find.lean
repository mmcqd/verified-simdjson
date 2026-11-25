import SimdJson.Proofs.StringEsc.FindHit
import SimdJson.Proofs.StringEsc.Load

/-!
# The escape loop: `.Lu_find_from`

From a cursor `i < size` (`x10`), the code finds the first backslash at or after `i` in Stage 1's
bitmap: `sl_Found` describes the registers `x8`, `x9` it leaves at `.Lu_seg`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (inputOf firstBackslash)

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*] $(loc)?)


theorem sl_k_w {ws : List Reg} {s t : State} {n : BitVec 5} {v : BitVec 64} (h : Keeps ws s t)
    (hr : Reg.gpr n ∈ ws) : Keeps ws s (t.writeReg64 (Reg.gpr n) v) := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun r' hr' => ?_, fun i => by simp [h.2.2.2 i]⟩
  have : r' ≠ Reg.gpr n := by intro e; subst e; exact hr' hr
  rw [Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]; exact h.2.2.1 r' hr'

theorem sl_k_ps {ws : List Reg} {s t : State} {ps : PState} (h : Keeps ws s t) :
    Keeps ws s (t.setPState ps) :=
  ⟨by simp [h.1], by simp [h.2.1], fun r hr => by simp [h.2.2.1 r hr], fun i => by simp [h.2.2.2 i]⟩

theorem sl_k_pc {ws : List Reg} {s t : State} {pc : BitVec 64} (h : Keeps ws s t) :
    Keeps ws s (t.setPC pc) :=
  ⟨by simp [h.1], by simp [h.2.1], fun r hr => by simp [h.2.2.1 r hr], fun i => by simp [h.2.2.2 i]⟩

theorem sl_k_mem {ws : List Reg} {s t : State} {m : Memory} (h : Keeps ws s t) :
    Keeps ws s (t.setMem m) :=
  ⟨by simp [h.1], by simp [h.2.1], fun r hr => by simp [h.2.2.1 r hr], fun i => by simp [h.2.2.2 i]⟩

theorem sl_k_refl {ws : List Reg} {s : State} (h : s.status = .Running) : Keeps ws s s :=
  ⟨h, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- `Keeps ws s (t.writeReg64 … .setPC …)` from `Keeps ws s t`. -/
macro "sl_keeps" h:term : tactic =>
  `(tactic| (repeat (first | exact $h | with_reducible refine sl_k_pc ?_ |
      with_reducible refine sl_k_ps ?_ | with_reducible refine sl_k_mem ?_ |
      with_reducible refine sl_k_w ?_ (by simp))))

/-- Two `Keeps` stretches with register lists inside `ws`. -/
theorem sl_k_comp {ws ws1 ws2 : List Reg} {s t u : State} (h1 : Keeps ws1 s t) (h2 : Keeps ws2 t u)
    (s1 : ∀ r, r ∈ ws1 → r ∈ ws) (s2 : ∀ r, r ∈ ws2 → r ∈ ws) : Keeps ws s u :=
  ⟨h2.1, h2.2.1.trans h1.2.1, fun r hr => (h2.2.2.1 r (fun h => hr (s2 r h))).trans
    (h1.2.2.1 r (fun h => hr (s1 r h))), fun i => (h2.2.2.2 i).trans (h1.2.2.2 i)⟩



/-- `x9` after a hit at the backslash `b`: `b`'s bitmap word with the bits below `b % 64` cleared. -/
def sl_X9 (input : ByteArray) (b : Nat) (m : BitVec 64) : Prop :=
  ∀ j, j < 64 → m.getLsbD j = (decide (b % 64 ≤ j) && (SimdJson.Spec.bsBitmapWord input (b / 64)).getLsbD j)

/-- What `.Lu_find_from` leaves for the first backslash `b`: `x8 = b` and `x9` per `sl_X9`, or (no
    backslash left) some `x8` from `size` to `size + 127`. -/
def sl_Found (c : Call) (b : Nat) (x8 x9 : BitVec 64) : Prop :=
  (b < c.input.size ∧ x8 = BitVec.ofNat 64 b ∧ sl_X9 c.input b x9) ∨
  (b = c.input.size ∧ c.input.size ≤ x8.toNat ∧ x8.toNat ≤ c.input.size + 127)

theorem sl_found_hit (c : Call) (k j0 : Nat) (m : BitVec 64) (h : StringEsc.Hit c.input k j0 m)
    (hs : c.input.size < 2 ^ 31) :
    sl_Found c (64 * k + StringEsc.ctz m) (BitVec.ofNat 64 (StringEsc.ctz m) + (BitVec.ofNat 64 k <<< 6)) m := by
  have hsz := h.lt_size
  have hlt := h.lt
  refine Or.inl ⟨hsz, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 6 = 64 from rfl]
    rw [Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := StringEsc.ctz m) (by omega),
      Nat.mod_eq_of_lt (a := k * 64) (by omega)]
    omega
  · intro j hj
    rw [h.bits j hj, show (64 * k + StringEsc.ctz m) % 64 = StringEsc.ctz m by omega,
      show (64 * k + StringEsc.ctz m) / 64 = k by omega]

theorem sl_find_head {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (i : Nat)
    (hpc : S.pc = base + 0x1abc#64) (hrun : S.status = .Running)
    (h10 : S.readReg64 .x10 = BitVec.ofNat 64 i) (h6 : S.readReg64 .x6 = c.bitmap)
    (hi : i < c.input.size) (hs : c.input.size < 2 ^ 31)
    (hhit : ∀ (S' : State) (w : BitVec 64) (k' : Nat), S'.pc = base + 0x1ae0#64 →
      Keeps [.x2, .x8, .x13, .x15] S S' → S'.readReg64 .x15 = w →
      S'.readReg64 .x13 = BitVec.ofNat 64 k' → w ≠ 0#64 →
      ((k' = i / 64 ∧ w = bmWord c (i / 64) &&& (BitVec.allOnes 64 <<< (i % 64))) ∨
       (k' = i / 64 + 1 ∧ bmWord c (i / 64) &&& (BitVec.allOnes 64 <<< (i % 64)) = 0#64 ∧
        w = bmWord c (i / 64 + 1))) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hzero : ∀ S' : State, S'.pc = base + 0x1af4#64 → Keeps [.x2, .x8, .x13, .x15] S S' →
      S'.readReg64 .x13 = BitVec.ofNat 64 (i / 64 + 1) →
      bmWord c (i / 64) &&& (BitVec.allOnes 64 <<< (i % 64)) = 0#64 → bmWord c (i / 64 + 1) = 0#64 →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1abc
  have hf1 := stage2_fetch base stage2_decode_0x1ac0
  have hf2 := stage2_fetch base stage2_decode_0x1ac4
  have hf3 := stage2_fetch base stage2_decode_0x1ac8
  have hf4 := stage2_fetch base stage2_decode_0x1acc
  have hf5 := stage2_fetch base stage2_decode_0x1ad0
  have hf6 := stage2_fetch base stage2_decode_0x1ad4
  have hf7 := stage2_fetch base stage2_decode_0x1ad8
  have hf8 := stage2_fetch base stage2_decode_0x1adc
  have h10' : S.readReg64 (Reg.gpr 10#5) = BitVec.ofNat 64 i := h10
  have h6' : S.readReg64 (Reg.gpr 6#5) = c.bitmap := h6
  wp_step
  wp_step
  have e13 : BitVec.ofNat 64 i >>> 6 = BitVec.ofNat 64 (i / 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have e15 : BitVec.ofNat 64 (i / 64) <<< 3 = BitVec.ofNat 64 (8 * (i / 64)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (a := i / 64) (by omega)]; omega
  have e8 : c.bitmap + BitVec.ofNat 64 (8 * (i / 64)) + 8#64 = c.bitmap + BitVec.ofNat 64 (8 * (i / 64 + 1)) := by
    rw [BitVec.add_assoc, show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 2
  have hk : i / 64 + 1 < c.blockCount + 1 := by simp only [Call.blockCount]; omega
  rw [e13, e15]
  refine SepWP.step_ldp64 (wb := none) (by simp) (by simp [hrun]) hf2
    (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (by simp only [evalAddrMode]; regs_simp []; simp) e8
    (load_bitmap base c entry d (i / 64) (by omega)) (load_bitmap base c entry d (i / 64 + 1) hk) rfl ?_
  generalize hw0 : bmWord c (i / 64) = w0 at hhit hzero
  generalize hw1 : bmWord c (i / 64 + 1) = w1 at hhit hzero
  simp only [applyWriteback]
  clear e13 e15 e8 hk h10 h6 hf0 hf1 hf2
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  wp_step
  have em : (18446744073709551615#64 <<< ((BitVec.ofNat 64 i).toNat % 64)) =
      BitVec.allOnes 64 <<< (i % 64) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega)]; rfl
  rw [em]; clear em
  wp_step
  wp_step
  wp_step
  have em : (18446744073709551615#64 <<< (i % 64)) = BitVec.allOnes 64 <<< (i % 64) := rfl
  simp only [em]; clear em
  generalize hm0 : w0 &&& BitVec.allOnes 64 <<< (i % 64) = m0 at hhit hzero
  have e1 : BitVec.ofNat 64 (i / 64) + 1#64 = BitVec.ofNat 64 (i / 64 + 1) := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  have hkeep : ∀ (v2 v8 v15 v13 : BitVec 64) (ps : PState) (pc : BitVec 64), Keeps [.x2, .x8, .x13, .x15] S
      ((((((S.writeReg64 (Reg.gpr 2#5) v2).writeReg64 (Reg.gpr 8#5) v8).writeReg64 (Reg.gpr 15#5) v15).writeReg64
        (Reg.gpr 13#5) v13).setPState ps).setPC pc) := by
    intro v2 v8 v15 v13 ps pc
    refine ⟨by simp [hrun], by simp, fun r hr => ?_, fun j => by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    obtain ⟨a2, a8, a13, a15⟩ := hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a2, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a8,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a13, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15]
  by_cases h0 : m0 = 0#64
  · subst h0
    simp only [beq_self_eq_true, not_true_eq_false, Bool.false_eq_true, if_false]
    wp_step
    by_cases h1 : w1 = 0#64
    · subst h1
      simp only [beq_self_eq_true, if_true]
      exact hzero _ (by simp) (hkeep _ _ _ _ _ _) (by regs_simp [e1]) rfl rfl
    · have hb1 : (w1 == 0#64) = false := by simpa using h1
      simp only [hb1, Bool.false_eq_true, if_false]
      exact hhit _ w1 (i / 64 + 1) (by simp) (hkeep _ _ _ _ _ _) (by regs_simp []) (by regs_simp [e1]) h1
        (Or.inr ⟨rfl, rfl, rfl⟩)
  · have hb : (m0 == 0#64) = false := by simpa using h0
    simp only [hb, Bool.not_false, if_true]
    wp_step
    exact hhit _ m0 (i / 64) (by simp) (hkeep _ _ _ _ _ _) (by regs_simp []) (by regs_simp []) h0
      (Or.inl ⟨rfl, rfl⟩)

theorem sl_keeps_trans {ws : List Reg} {s t u : State} (h1 : Keeps ws s t) (h2 : Keeps ws t u) :
    Keeps ws s u :=
  ⟨h2.1, h2.2.1.trans h1.2.1, fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
    fun i => (h2.2.2.2 i).trans (h1.2.2.2 i)⟩

theorem sl_keeps_mono {ws ws' : List Reg} {s t : State} (h : Keeps ws s t)
    (hw : ∀ r, r ∈ ws → r ∈ ws') : Keeps ws' s t :=
  ⟨h.1, h.2.1, fun r hr => h.2.2.1 r (fun h' => hr (hw r h')), h.2.2.2⟩

theorem sl_clz_le (bv : BitVec 64) : countLeadingZeros bv ≤ 64 := by
  unfold countLeadingZeros
  suffices ∀ k, countLeadingZeros.loop bv k ≤ 64 from this 64
  intro k
  induction k with
  | zero => simp [countLeadingZeros.loop]
  | succ k ih => simp only [countLeadingZeros.loop]; split <;> omega

theorem sl_x8_val (t k : Nat) (ht : t ≤ 64) (hk : k < 2 ^ 40) :
    (BitVec.ofNat 64 t + (BitVec.ofNat 64 k <<< 6)).toNat = t + 64 * k := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    show (2 : Nat) ^ 6 = 64 from rfl]
  rw [Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := t) (by omega),
    Nat.mod_eq_of_lt (a := k * 64) (by omega)]
  omega

/-- Label `4:` of `.Lu_find_from` (`0x1ae0`), with the first backslash `fb i` known from the word
    `w` of block `k'` (or past the input, when `k'` is the word after the last block). -/
theorem sl_hit_fin {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (S : State) (w : BitVec 64) (k' j0 i : Nat)
    (hpc : S.pc = base + 0x1ae0#64) (hrun : S.status = .Running)
    (h15 : S.readReg64 .x15 = w) (h13 : S.readReg64 .x13 = BitVec.ofNat 64 k')
    (hs : c.input.size < 2 ^ 31)
    (hf : (k' < c.blockCount ∧ StringEsc.Hit c.input k' j0 w ∧
        firstBackslash (inputOf c.input) i = 64 * k' + StringEsc.ctz w) ∨
      (k' = c.blockCount ∧ firstBackslash (inputOf c.input) i = c.input.size))
    (hk : ∀ S' : State, S'.pc = base + 0x1a14#64 → Keeps [.x8, .x9, .x15] S S' →
      sl_Found c (firstBackslash (inputOf c.input) i) (S'.readReg64 .x8) (S'.readReg64 .x9) →
      SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  refine find_hit base S w _ hpc hrun h15 h13 ?_
  intro S' hpc' hK h9 h8
  refine hk S' hpc' hK ?_
  rw [h9, h8]
  rcases hf with ⟨_, hh, hfb⟩ | ⟨hk', hfb⟩
  · rw [hfb]; exact sl_found_hit c k' j0 w hh hs
  · rw [hfb]
    have hc : StringEsc.ctz w ≤ 64 := sl_clz_le _
    have hb1 : 64 * c.blockCount ≤ c.input.size + 63 := by simp only [Call.blockCount]; omega
    have hb2 : c.input.size ≤ 64 * c.blockCount := by simp only [Call.blockCount]; omega
    have := sl_x8_val (StringEsc.ctz w) k' hc (by omega)
    refine Or.inr ⟨rfl, ?_, ?_⟩ <;> rw [this] <;> omega

/-- `sub x8, x1, x0; b .Lu_seg` (`0x1b18`). -/
theorem sl_find_none {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (S : State)
    (hpc : S.pc = base + 0x1b18#64) (hrun : S.status = .Running)
    (h0 : S.readReg64 .x0 = c.buf) (h1 : S.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size)
    (hk : ∀ S' : State, S'.pc = base + 0x1a14#64 → Keeps [.x8] S S' →
      S'.readReg64 .x8 = BitVec.ofNat 64 c.input.size → SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf0 := stage2_fetch base stage2_decode_0x1b18
  have hf1 := stage2_fetch base stage2_decode_0x1b1c
  have h0' : S.readReg64 (Reg.gpr 0#5) = c.buf := h0
  have h1' : S.readReg64 (Reg.gpr 1#5) = c.buf + BitVec.ofNat 64 c.input.size := h1
  wp_step
  wp_step
  refine hk _ (by simp) ⟨by simp [hrun], by simp, fun r hr => ?_, fun j => by simp⟩ ?_
  · have : r ≠ .x8 := by intro h; subst h; simp at hr
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]
  · regs_simp []; bv_omega

theorem sl_shl3 (k : Nat) (hk : k < 2 ^ 40) : BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := k) (by omega)]; omega

/-- `add x13, x13, #1; cmp x13, x10; b.hi 5f` (`0x1b00`). -/
theorem sl_scan_cmp {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (S : State) (j : Nat)
    (hpc : S.pc = base + 0x1b00#64) (hrun : S.status = .Running) (hs : c.input.size < 2 ^ 31)
    (h13 : S.readReg64 .x13 = BitVec.ofNat 64 j)
    (h10 : S.readReg64 .x10 = BitVec.ofNat 64 (c.blockCount - 1)) (hj : j ≤ c.blockCount)
    (hover : c.blockCount ≤ j + 1 → ∀ S' : State, S'.pc = base + 0x1b18#64 → Keeps [.x13] S S' →
      SepWP (machineCode base) target_pc S' P post)
    (hin : j + 1 < c.blockCount → ∀ S' : State, S'.pc = base + 0x1b0c#64 → Keeps [.x13] S S' →
      S'.readReg64 .x13 = BitVec.ofNat 64 (j + 1) → SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf0 := stage2_fetch base stage2_decode_0x1b00
  have hf1 := stage2_fetch base stage2_decode_0x1b04
  have hf2 := stage2_fetch base stage2_decode_0x1b08
  have h13' : S.readReg64 (Reg.gpr 13#5) = BitVec.ofNat 64 j := h13
  have h10' : S.readReg64 (Reg.gpr 10#5) = BitVec.ofNat 64 (c.blockCount - 1) := h10
  wp_step
  wp_step
  wp_step
  have hb1 : c.blockCount ≤ 2 ^ 31 := by simp only [Call.blockCount]; omega
  have e1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  rw [e1]
  have hult : (BitVec.ofNat 64 (c.blockCount - 1)).ult (BitVec.ofNat 64 (j + 1)) = true ↔
      c.blockCount - 1 < j + 1 := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hK : ∀ (ps : PState) (pc : BitVec 64), Keeps [.x13] S
      (((S.writeReg64 (Reg.gpr 13#5) (BitVec.ofNat 64 (j + 1))).setPState ps).setPC pc) := by
    intro ps pc; sl_keeps (sl_k_refl hrun)
  by_cases hc : c.blockCount - 1 < j + 1
  · rw [if_pos (hult.2 hc)]
    exact hover (by omega) _ (by simp) (hK _ _)
  · rw [if_neg (fun h => hc (hult.1 h))]
    exact hin (by omega) _ (by simp) (hK _ _) (by regs_simp [])

/-- `ldr x15, [x6, x13, lsl #3]; cbz x15, 6b; b 4b` (`0x1b0c`). -/
theorem sl_scan_ld {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (k : Nat)
    (hpc : S.pc = base + 0x1b0c#64) (hrun : S.status = .Running) (hs : c.input.size < 2 ^ 31)
    (h13 : S.readReg64 .x13 = BitVec.ofNat 64 k) (h6 : S.readReg64 .x6 = c.bitmap)
    (hk : k < c.blockCount)
    (hzero : bmWord c k = 0#64 → ∀ S' : State, S'.pc = base + 0x1b00#64 → Keeps [.x15] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hnz : bmWord c k ≠ 0#64 → ∀ S' : State, S'.pc = base + 0x1ae0#64 → Keeps [.x15] S S' →
      S'.readReg64 .x15 = bmWord c k → SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf3 := stage2_fetch base stage2_decode_0x1b0c
  have hf4 := stage2_fetch base stage2_decode_0x1b10
  have hf5 := stage2_fetch base stage2_decode_0x1b14
  have hb1 : c.blockCount ≤ 2 ^ 31 := by simp only [Call.blockCount]; omega
  refine SepWP.step_ldr64 (ea := c.bitmap + BitVec.ofNat 64 (8 * k)) (wb := none) hpc
    hrun hf3 (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]) ?_
    (load_bitmap base c entry d k (by omega)) rfl ?_
  · have h13' : S.readReg64 (Reg.gpr 13#5) = BitVec.ofNat 64 k := h13
    have h6' : S.readReg64 (Reg.gpr 6#5) = c.bitmap := h6
    simp only [evalAddrMode, h6', h13', extendVal]
    rw [sl_shl3 k (by omega)]
  · simp only [applyWriteback]
    generalize hw : bmWord c k = w at hzero hnz
    clear hw h13 h6 hb1 hs hk hf3
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    wp_step
    by_cases h0 : w = 0#64
    · subst h0
      simp only [beq_self_eq_true, if_true]
      exact hzero rfl _ (by simp) (by sl_keeps (sl_k_refl hrun))
    · have hb : (w == 0#64) = false := by simpa using h0
      simp only [hb, Bool.false_eq_true, if_false]
      wp_step
      exact hnz h0 _ (by simp) (by sl_keeps (sl_k_refl hrun)) (by regs_simp [])

/-- The scan loop of `.Lu_find_from` (`6:` at `0x1b00`): no backslash at or after the cursor `i`
    before block `j + 1`. -/
theorem sl_scan {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (i : Nat) (Sref : State)
    (hs : c.input.size < 2 ^ 31)
    (h0 : Sref.readReg64 .x0 = c.buf) (h1 : Sref.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size)
    (h6 : Sref.readReg64 .x6 = c.bitmap)
    (hk : ∀ S' : State, S'.pc = base + 0x1a14#64 → Keeps [.x2, .x8, .x9, .x10, .x13, .x15] Sref S' →
      sl_Found c (firstBackslash (inputOf c.input) i) (S'.readReg64 .x8) (S'.readReg64 .x9) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    ∀ n j (S : State), c.blockCount + 1 - j ≤ n → S.pc = base + 0x1b00#64 →
      Keeps [.x2, .x8, .x10, .x13, .x15] Sref S → S.readReg64 .x13 = BitVec.ofNat 64 j →
      S.readReg64 .x10 = BitVec.ofNat 64 (c.blockCount - 1) → j ≤ c.blockCount →
      firstBackslash (inputOf c.input) i = firstBackslash (inputOf c.input) (64 * (j + 1)) →
      SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  intro n
  induction n with
  | zero => intro j S hn _ _ _ _ hj; omega
  | succ n ih =>
    intro j S hn hpc hK h13 h10 hj hfb
    have hb1 : 64 * c.blockCount ≤ c.input.size + 63 := by simp only [Call.blockCount]; omega
    have hb2 : c.input.size ≤ 64 * c.blockCount := by simp only [Call.blockCount]; omega
    refine sl_scan_cmp base c S j hpc hK.1 hs h13 h10 hj ?_ ?_
    · intro hover S1 hpc1 hK1
      have hK1' := sl_k_comp (ws := [.x2, .x8, .x10, .x13, .x15]) hK hK1 (fun r h => h)
        (fun r h => by simp at h; simp [h])
      refine sl_find_none base c S1 hpc1 hK1.1 (by rw [hK1'.2.2.1 _ (by simp)]; exact h0)
        (by rw [hK1'.2.2.1 _ (by simp)]; exact h1) ?_
      intro S' hpc' hK' h8
      refine hk S' hpc' (sl_k_comp hK1' hK' (fun r h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h <;> simp [h]) (fun r h => by simp at h; simp [h])) ?_
      rw [h8, hfb, StringEsc.fb_end c.input (j + 1) (by omega)]
      refine Or.inr ⟨rfl, ?_, ?_⟩ <;> simp only [BitVec.toNat_ofNat] <;>
        rw [Nat.mod_eq_of_lt (by omega)] <;> omega
    · intro hin S1 hpc1 hK1 h13'
      have hK1' := sl_k_comp (ws := [.x2, .x8, .x10, .x13, .x15]) hK hK1 (fun r h => h)
        (fun r h => by simp at h; simp [h])
      have hwb : bmWord c (j + 1) = SimdJson.Spec.bsBitmapWord c.input (j + 1) := by
        simp [bmWord, hin]
      have hw := StringEsc.fb_word c.input (j + 1)
      rw [← hwb] at hw
      refine sl_scan_ld base c entry d S1 (j + 1) hpc1 hK1.1 hs h13'
        (by rw [hK1'.2.2.1 _ (by simp)]; exact h6) hin ?_ ?_
      · intro hz S2 hpc2 hK2
        have hK2' := sl_k_comp (ws := [.x2, .x8, .x10, .x13, .x15]) hK1' hK2 (fun r h => h)
          (fun r h => by simp at h; simp [h])
        refine ih (j + 1) S2 (by omega) hpc2 hK2' ?_ ?_ (by omega) ?_
        · rw [hK2.2.2.1 _ (by simp)]; exact h13'
        · rw [hK2.2.2.1 _ (by simp), hK1.2.2.1 _ (by simp)]; exact h10
        · rw [hfb, hw.2 hz]
      · intro hz S2 hpc2 hK2 h15
        refine sl_hit_fin base c S2 _ (j + 1) 0 i hpc2 hK2.1 h15
          (by rw [hK2.2.2.1 _ (by simp)]; exact h13') hs (Or.inl ⟨hin, hw.1 hz, ?_⟩) ?_
        · rw [hfb]; have := (hw.1 hz).fb; rwa [Nat.add_zero] at this
        · intro S' hpc' hK' hF
          refine hk S' hpc' ?_ hF
          refine sl_k_comp (sl_k_comp (ws := [.x2, .x8, .x10, .x13, .x15]) hK1' hK2 (fun r h => h)
            (fun r h => by simp at h; simp [h])) hK' (fun r h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
              rcases h with h | h | h | h | h <;> simp [h]) (fun r h => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
              rcases h with h | h | h <;> simp [h])

/-- `sub x10, x1, x0; sub x10, x10, #1; lsr x10, x10, #6` (`0x1af4`). -/
theorem sl_scan_setup {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (S : State)
    (hpc : S.pc = base + 0x1af4#64) (hrun : S.status = .Running)
    (h0 : S.readReg64 .x0 = c.buf) (h1 : S.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size)
    (hpos : 0 < c.input.size) (hs : c.input.size < 2 ^ 31)
    (hk : ∀ S' : State, S'.pc = base + 0x1b00#64 → Keeps [.x10] S S' →
      S'.readReg64 .x10 = BitVec.ofNat 64 (c.blockCount - 1) → SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf0 := stage2_fetch base stage2_decode_0x1af4
  have hf1 := stage2_fetch base stage2_decode_0x1af8
  have hf2 := stage2_fetch base stage2_decode_0x1afc
  have h0' : S.readReg64 (Reg.gpr 0#5) = c.buf := h0
  have h1' : S.readReg64 (Reg.gpr 1#5) = c.buf + BitVec.ofNat 64 c.input.size := h1
  wp_step
  wp_step
  wp_step
  refine hk _ (by simp) (by sl_keeps (sl_k_refl hrun)) ?_
  regs_simp []
  have e : c.buf + BitVec.ofNat 64 c.input.size - c.buf - 1#64 = BitVec.ofNat 64 (c.input.size - 1) := by
    have := c.input.size
    bv_omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Call.blockCount]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`.Lu_find_from`** (`0x1abc`) from the cursor `i < size` in `x10`: reaches `.Lu_seg` with
    `x8`, `x9` as `sl_Found` says for the first backslash at or after `i`. -/
theorem sl_find {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (i : Nat)
    (hpc : S.pc = base + 0x1abc#64) (hrun : S.status = .Running)
    (h10 : S.readReg64 .x10 = BitVec.ofNat 64 i)
    (h0 : S.readReg64 .x0 = c.buf) (h1 : S.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size)
    (h6 : S.readReg64 .x6 = c.bitmap) (hi : i < c.input.size) (hs : c.input.size < 2 ^ 31)
    (hk : ∀ S' : State, S'.pc = base + 0x1a14#64 → Keeps [.x2, .x8, .x9, .x10, .x13, .x15] S S' →
      sl_Found c (firstBackslash (inputOf c.input) i) (S'.readReg64 .x8) (S'.readReg64 .x9) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hb1 : 64 * c.blockCount ≤ c.input.size + 63 := by simp only [Call.blockCount]; omega
  have hb2 : c.input.size ≤ 64 * c.blockCount := by simp only [Call.blockCount]; omega
  have hkb : i / 64 < c.blockCount := by omega
  have hw0 : bmWord c (i / 64) = SimdJson.Spec.bsBitmapWord c.input (i / 64) := by simp [bmWord, hkb]
  have hm := StringEsc.fb_masked c.input i
  rw [← hw0] at hm
  refine sl_find_head base c entry d S i hpc hrun h10 h6 hi hs ?_ ?_
  · intro S1 w k' hpc1 hK1 h15 h13 hne hcase
    refine sl_hit_fin base c S1 w k' (if k' = i / 64 then i % 64 else 0) i hpc1 hK1.1 h15 h13 hs ?_ ?_
    · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, hz, rfl⟩
      · refine Or.inl ⟨hkb, ?_, ?_⟩
        · rw [if_pos rfl]; exact hm.1 hne
        · have := (hm.1 hne).fb; rwa [show 64 * (i / 64) + i % 64 = i by omega] at this
      · rw [if_neg (by omega)]
        have hfi := hm.2 hz
        by_cases hlt : i / 64 + 1 < c.blockCount
        · have hwb : bmWord c (i / 64 + 1) = SimdJson.Spec.bsBitmapWord c.input (i / 64 + 1) := by
            simp [bmWord, hlt]
          have hw := StringEsc.fb_word c.input (i / 64 + 1)
          rw [← hwb] at hw
          refine Or.inl ⟨hlt, hw.1 hne, ?_⟩
          rw [hfi]; have := (hw.1 hne).fb; rwa [Nat.add_zero] at this
        · refine Or.inr ⟨by omega, ?_⟩
          rw [hfi, StringEsc.fb_end c.input (i / 64 + 1) (by omega)]
    · intro S' hpc' hK' hF
      refine hk S' hpc' (sl_k_comp hK1 hK' (fun r h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h <;> simp [h]) (fun r h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h])) hF
  · intro S1 hpc1 hK1 h13 hz0 hz1
    refine sl_scan_setup base c S1 hpc1 hK1.1 (by rw [hK1.2.2.1 _ (by simp)]; exact h0)
      (by rw [hK1.2.2.1 _ (by simp)]; exact h1) (by omega) hs ?_
    intro S2 hpc2 hK2 h10'
    have hK12 : Keeps [.x2, .x8, .x10, .x13, .x15] S S2 := sl_k_comp hK1 hK2 (fun r h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h <;> simp [h]) (fun r h => by simp at h; simp [h])
    refine sl_scan base c entry d i S hs h0 h1 h6 hk (c.blockCount + 1) (i / 64 + 1) S2 (by omega)
      hpc2 hK12 (by rw [hK2.2.2.1 _ (by simp)]; exact h13) h10' (by omega) ?_
    rw [hm.2 hz0]
    by_cases hlt : i / 64 + 1 < c.blockCount
    · have hwb : bmWord c (i / 64 + 1) = SimdJson.Spec.bsBitmapWord c.input (i / 64 + 1) := by
        simp [bmWord, hlt]
      have hw := StringEsc.fb_word c.input (i / 64 + 1)
      rw [← hwb] at hw
      exact hw.2 hz1
    · rw [StringEsc.fb_end c.input (i / 64 + 1) (by omega),
        StringEsc.fb_end c.input (i / 64 + 1 + 1) (by omega)]

end SimdJson.Stage2
