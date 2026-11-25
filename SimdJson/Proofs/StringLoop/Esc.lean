import SimdJson.Proofs.StringLoop.Seg
import SimdJson.Proofs.StringEsc.Tables
import SimdJson.Proofs.NumMant.Steps

/-!
# The escape loop: after a segment (`0x1a70`), a simple escape, `.Lu_special`, `.Lu_find`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Model.Stage2 (inputOf firstBackslash)
open SimdJson.Stage2.NumMant (numRd load_pad8)

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*] $(loc)?)

/-- A byte of the table block. -/
theorem sl_load_table (base : BitVec 64) (c : Call) (entry : State) (d : Data) (b : Nat)
    (hb : b < SimdJson.Format.Stage2Tables.size) :
    SepLoad8 (c.tables + BitVec.ofNat 64 b) (LiveMemory base c entry d)
      (BitVec.ofNat 8 (SimdJson.Format.Stage2Tables.byteAt b)) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad8.left (SepLoad8.right (SepLoad8.right (SepLoad8.right ?_)))
  have h := SepLoad8.of_pointsToBytesRO (a := c.tables + BitVec.ofNat 64 b)
    (P := (c.tables ↦ᵣ SimdJson.Format.Stage2Tables.tableBytes.map UInt8.toBitVec) ∗ emp) (F := emp)
    (off := b) rfl (by simp [SimdJson.Format.Stage2Tables.tableBytes]; omega) rfl
  rw [sepConj_emp] at h
  have hv : (SimdJson.Format.Stage2Tables.tableBytes.map UInt8.toBitVec).getD b 0#8 =
      BitVec.ofNat 8 (SimdJson.Format.Stage2Tables.byteAt b) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, SimdJson.Format.Stage2Tables.tableBytes, List.getElem?_map,
      List.getElem?_range hb]
    rfl
  rw [hv] at h
  exact h

/-- `cmp x12, x11; b.hs .Lu_done` (`0x1a70`). -/
theorem sl_at2 {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (S : State) (i q : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1a70#64) (hrun : S.status = .Running)
    (h11 : S.readReg64 .x11 = c.buf + BitVec.ofNat 64 q)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 i)
    (hq : q < c.input.size) (hi : i ≤ q)
    (hdone : q ≤ i → ∀ S' : State, S'.pc = base + 0x1cd0#64 → Keeps [] S S' →
      SepWP (machineCode base) target_pc S' P post)
    (hesc : i < q → ∀ S' : State, S'.pc = base + 0x1a78#64 → Keeps [] S S' →
      SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf0 := stage2_fetch base stage2_decode_0x1a70
  have hf1 := stage2_fetch base stage2_decode_0x1a74
  have hnw := hwf.input_no_wrap
  have hle := sl_ule_buf c.buf q i (by omega) (by omega)
  have h11' : S.readReg64 (Reg.gpr 11#5) = c.buf + BitVec.ofNat 64 q := h11
  have h12' : S.readReg64 (Reg.gpr 12#5) = c.buf + BitVec.ofNat 64 i := h12
  clear hnw h11 h12
  wp_step
  wp_step
  by_cases hc : q ≤ i
  · rw [if_pos (by simp [hc])]
    exact hdone hc _ (by simp) (sl_k_pc (sl_k_ps (sl_k_refl hrun)))
  · rw [if_neg (by simp [hc])]
    exact hesc (by omega) _ (by simp) (sl_k_pc (sl_k_ps (sl_k_refl hrun)))

/-- `ldrb w10, [x12, #1]; add x15, x7, #512; ldrb w15, [x15, x10]; cmp w15, #1; b.ls .Lu_special`
    (`0x1a78`): the escape table entry `m` of the byte after the backslash at `i`. -/
theorem sl_esc_head {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (i : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1a78#64) (hrun : S.status = .Running)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 i) (h7 : S.readReg64 .x7 = c.tables)
    (hi : i + 1 < c.input.size + 64)
    (hbig : 1 < SimdJson.Format.Stage2Tables.escapeMap (numRd c (i + 1)).toNat →
      ∀ S' : State, S'.pc = base + 0x1a8c#64 → Keeps [.x10, .x15] S S' →
      S'.readReg64 .x15 = BitVec.ofNat 64 (SimdJson.Format.Stage2Tables.escapeMap (numRd c (i + 1)).toNat) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hsmall : SimdJson.Format.Stage2Tables.escapeMap (numRd c (i + 1)).toNat ≤ 1 →
      ∀ S' : State, S'.pc = base + 0x1b20#64 → Keeps [.x10, .x15] S S' →
      S'.readReg64 .x15 = BitVec.ofNat 64 (SimdJson.Format.Stage2Tables.escapeMap (numRd c (i + 1)).toNat) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1a78
  have hf1 := stage2_fetch base stage2_decode_0x1a7c
  have hf2 := stage2_fetch base stage2_decode_0x1a80
  have hf3 := stage2_fetch base stage2_decode_0x1a84
  have hf4 := stage2_fetch base stage2_decode_0x1a88
  refine SepWP.step_ldr8 (ea := c.buf + BitVec.ofNat 64 (i + 1)) (wb := none) hpc hrun hf0 rfl ?_
    (load_pad8 base c entry d (i + 1) hwf hi) rfl ?_
  · simp only [evalAddrMode, h12]
    rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  simp only [applyWriteback, State.writeReg, BitVec.add_assoc, BitVec.reduceAdd]
  generalize numRd c (i + 1) = ch at hbig hsmall
  have hch := ch.toNat_lt
  have e : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 ch.toBitVec)) =
      BitVec.ofNat 64 ch.toNat := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [e]; clear e
  have h7' : S.readReg64 (Reg.gpr 7#5) = c.tables := h7
  clear h12 h7
  wp_step
  have hlt : SimdJson.Format.Stage2Tables.escapeMap ch.toNat < 256 := by
    unfold SimdJson.Format.Stage2Tables.escapeMap; repeat' split
    all_goals omega
  have hload := sl_load_table base c entry d (512 + ch.toNat) (by
    simp [SimdJson.Format.Stage2Tables.size]; omega)
  rw [StringEsc.byteAt_esc _ hch, show c.tables + BitVec.ofNat 64 (512 + ch.toNat) =
    c.tables + 512#64 + BitVec.ofNat 64 ch.toNat by
      rw [BitVec.add_assoc, BitVec.ofNat_add]] at hload
  refine step_ldrb_reg (by simp) (by simp [hrun]) hf2 (by regs_simp [h7']) (by regs_simp []) hload rfl ?_
  generalize SimdJson.Format.Stage2Tables.escapeMap ch.toNat = m at hbig hsmall hlt
  have e2 : (BitVec.ofNat 8 m).zeroExtend 64 = BitVec.ofNat 64 m := by
    apply BitVec.eq_of_toNat_eq; simp; try omega
  rw [e2]; clear e2 hload
  wp_step
  wp_step
  have hule : (BitVec.truncate 32 (BitVec.ofNat 64 m)).ule 1#32 = decide (m ≤ 1) := by
    simp only [BitVec.ule, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := m) (by omega), Nat.mod_eq_of_lt (a := m) (by omega)]
  rw [hule]
  by_cases hc : m ≤ 1
  · rw [if_pos (by simp [hc])]
    exact hsmall hc _ (by simp) (by sl_keeps (sl_k_refl hrun)) (by regs_simp [])
  · rw [if_neg (by simp [hc])]
    exact hbig (by omega) _ (by simp) (by sl_keeps (sl_k_refl hrun)) (by regs_simp [])

/-- `.Lu_special` (`0x1b20`): `cbz w15, .Lfail; add x13, x7, #768`. -/
theorem sl_special {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (S : State) (m : Nat)
    (hpc : S.pc = base + 0x1b20#64) (hrun : S.status = .Running)
    (h15 : S.readReg64 .x15 = BitVec.ofNat 64 m) (h7 : S.readReg64 .x7 = c.tables) (hm : m ≤ 1)
    (hfail : m = 0 → ∀ S' : State, S'.pc = base + Stage2Labels.fail → Keeps [] S S' →
      SepWP (machineCode base) target_pc S' P post)
    (hu : m = 1 → ∀ S' : State, S'.pc = base + 0x1b28#64 → Keeps [.x13] S S' →
      S'.readReg64 .x13 = c.tables + 768#64 → SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf0 := stage2_fetch base stage2_decode_0x1b20
  have hf1 := stage2_fetch base stage2_decode_0x1b24
  have h15' : S.readReg64 (Reg.gpr 15#5) = BitVec.ofNat 64 m := h15
  have h7' : S.readReg64 (Reg.gpr 7#5) = c.tables := h7
  clear h15 h7
  wp_step
  have hz : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m)) == 0#64) = decide (m = 0) := by
    rcases (show m = 0 ∨ m = 1 by omega) with h | h <;> subst h <;> decide
  rw [hz]
  by_cases h0 : m = 0
  · rw [if_pos (by simp [h0])]
    exact hfail h0 _ (by simp [Stage2Labels.fail]) (sl_k_pc (sl_k_refl hrun))
  · rw [if_neg (by simp [h0])]
    wp_step
    exact hu (by omega) _ (by simp) (by sl_keeps (sl_k_refl hrun)) (by regs_simp [])

theorem sl_and_m64 (b : Nat) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 b &&& -64#64) = BitVec.ofNat 64 (64 * (b / 64)) := by
  have h : ∀ x : BitVec 64, (x &&& -64#64) = (x >>> 6) <<< 6 := by intro x; bv_decide
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := b) (by omega)]
  have : b / 2 ^ 6 * 2 ^ 6 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  simp only [show (2 : Nat) ^ 6 = 64 from rfl]; omega

theorem sl_found_of_hit (c : Call) (k j0 : Nat) (m x8 : BitVec 64) (h : StringEsc.Hit c.input k j0 m)
    (hx8 : x8 = BitVec.ofNat 64 (64 * k + StringEsc.ctz m)) :
    sl_Found c (64 * k + StringEsc.ctz m) x8 m := by
  have hlt := h.lt
  refine Or.inl ⟨h.lt_size, hx8, ?_⟩
  intro j hj
  rw [h.bits j hj, show (64 * k + StringEsc.ctz m) % 64 = StringEsc.ctz m by omega,
    show (64 * k + StringEsc.ctz m) / 64 = k by omega]

/-- **A simple escape** (`0x1a8c`): store the decoded byte `m`, step the cursor past the escape, and
    clear the backslash and the escaped byte from `x9`. -/
theorem sl_simple {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (D : Data) (S : State) (b dst m : Nat) (w : BitVec 64)
    (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1a8c#64) (hrun : S.status = .Running)
    (h14 : S.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 dst)
    (h15 : S.readReg64 .x15 = BitVec.ofNat 64 m) (hm : m < 256)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 b) (h8 : S.readReg64 .x8 = BitVec.ofNat 64 b)
    (h9 : S.readReg64 .x9 = w) (hw : sl_X9 c.input b w) (hb : b < c.input.size)
    (hroom : dst + 1 ≤ D.str.length)
    (hzero : ∀ S' : State, S'.pc = base + 0x1ab8#64 → Keeps [.x8, .x9, .x10, .x12, .x14] S S' →
      S'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (b + 2) →
      S'.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (dst + 1) →
      SepWP (machineCode base) target_pc S'
        (LiveMemory base c entry { D with str := ByteSlice.write8 D.str dst (BitVec.ofNat 8 m) }) post)
    (hnz : ∀ S' : State, S'.pc = base + 0x1a14#64 → Keeps [.x8, .x9, .x10, .x12, .x14] S S' →
      S'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (b + 2) →
      S'.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (dst + 1) →
      sl_Found c (firstBackslash (inputOf c.input) (b + 2)) (S'.readReg64 .x8) (S'.readReg64 .x9) →
      SepWP (machineCode base) target_pc S'
        (LiveMemory base c entry { D with str := ByteSlice.write8 D.str dst (BitVec.ofNat 8 m) }) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry D) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1a8c
  have hf1 := stage2_fetch base stage2_decode_0x1a90
  have hf2 := stage2_fetch base stage2_decode_0x1a94
  have hf3 := stage2_fetch base stage2_decode_0x1a98
  have hf4 := stage2_fetch base stage2_decode_0x1a9c
  have hf5 := stage2_fetch base stage2_decode_0x1aa0
  have hf6 := stage2_fetch base stage2_decode_0x1aa4
  have hf7 := stage2_fetch base stage2_decode_0x1aa8
  have hf8 := stage2_fetch base stage2_decode_0x1aac
  have hf9 := stage2_fetch base stage2_decode_0x1ab0
  have hf10 := stage2_fetch base stage2_decode_0x1ab4
  have hsz := hwf.size_lt_2GiB
  refine SepWP.step_str8 (wb := some (Reg.gpr 14#5, c.strbuf + BitVec.ofNat 64 dst + 1#64))
    hpc hrun hf0 rfl (by simp only [evalAddrMode]; rw [show S.readReg64 (Reg.gpr 14#5) = _ from h14])
    ?_ (store8_str base c entry D dst (BitVec.ofNat 8 m) hroom) rfl ?_
  · rw [Arm64.State.readReg32, show S.readReg64 (Reg.gpr 15#5) = _ from h15]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  intro mem
  simp only [applyWriteback, BitVec.add_assoc, BitVec.reduceAdd]
  have h12' : S.readReg64 (Reg.gpr 12#5) = c.buf + BitVec.ofNat 64 b := h12
  have h8' : S.readReg64 (Reg.gpr 8#5) = BitVec.ofNat 64 b := h8
  have h9' : S.readReg64 (Reg.gpr 9#5) = w := h9
  clear h12 h8 h9 h14 h15 hf0
  wp_step
  wp_step
  wp_step
  wp_step
  have eb : (BitVec.ofNat 64 b).toNat % 64 = b % 64 := by simp; try omega
  simp only [eb]
  clear eb
  have hbics := StringEsc.fb_bics c.input b w hw
  generalize w &&& ~~~(3#64 <<< (b % 64)) = w' at hbics ⊢
  have e12 : c.buf + BitVec.ofNat 64 b + 2#64 = c.buf + BitVec.ofNat 64 (b + 2) := by
    rw [BitVec.add_assoc, show (2#64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  have e14 : c.strbuf + (BitVec.ofNat 64 dst + 1#64) = c.strbuf + BitVec.ofNat 64 (dst + 1) := by
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  wp_step
  by_cases h0 : w' = 0#64
  · subst h0
    simp only [beq_self_eq_true, if_true]
    exact hzero _ (by simp) (by sl_keeps (sl_k_refl hrun)) (by regs_simp [e12]) (by regs_simp [e14])
  · have hb0 : (w' == 0#64) = false := by simpa using h0
    simp only [hb0, Bool.false_eq_true, if_false]
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    have hc : w'.reverse.clz = BitVec.ofNat 64 (StringEsc.ctz w') := by
      rw [← ProofLib.reverseBits_eq_reverse, ← ProofLib.ofNat_countLeadingZeros64]
    obtain ⟨hhit, hfb⟩ := hbics h0
    have hand := sl_and_m64 b (by omega)
    refine hnz _ (by simp) (by sl_keeps (sl_k_refl hrun)) (by regs_simp []) (by regs_simp []) ?_
    rw [hfb]
    refine sl_found_of_hit c (b / 64) _ _ _ hhit ?_
    regs_simp [hc, hand]
    rw [← BitVec.ofNat_add]

/-- **`.Lu_find`** (`0x1ab8`): `sub x10, x12, x0`, then `.Lu_find_from` at the cursor `i < size`. -/
theorem sl_find_at {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (i : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1ab8#64) (hrun : S.status = .Running)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 i)
    (h0 : S.readReg64 .x0 = c.buf) (h1 : S.readReg64 .x1 = c.buf + BitVec.ofNat 64 c.input.size)
    (h6 : S.readReg64 .x6 = c.bitmap) (hi : i < c.input.size)
    (hk : ∀ S' : State, S'.pc = base + 0x1a14#64 → Keeps [.x2, .x8, .x9, .x10, .x13, .x15] S S' →
      sl_Found c (firstBackslash (inputOf c.input) i) (S'.readReg64 .x8) (S'.readReg64 .x9) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1ab8
  have h12' : S.readReg64 (Reg.gpr 12#5) = c.buf + BitVec.ofNat 64 i := h12
  have h0' : S.readReg64 (Reg.gpr 0#5) = c.buf := h0
  wp_step
  have hK : Keeps [.x10] S ((S.writeReg64 (Reg.gpr 10#5) (c.buf + BitVec.ofNat 64 i - c.buf)).setPC
      (base + 6844#64)) := by sl_keeps (sl_k_refl hrun)
  refine sl_find base c entry d _ i (by simp) (by simp [hrun]) ?_ ?_ ?_ ?_ hi hwf.size_lt_2GiB ?_
  · regs_simp []; bv_omega
  · rw [hK.2.2.1 _ (by simp)]; exact h0
  · rw [hK.2.2.1 _ (by simp)]; exact h1
  · rw [hK.2.2.1 _ (by simp)]; exact h6
  · intro S' hpc' hK' hF
    exact hk S' hpc' (sl_k_comp hK hK' (by sl_sub) (fun r h => h)) hF

end SimdJson.Stage2
