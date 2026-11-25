import SimdJson.Proofs.StringLoop.Esc
import SimdJson.Proofs.NumTail.ExpMem

/-!
# The escape loop: `HEX4` at `.Lu_u_loop` (`0x1b28`) and in `.Lu_surrogate` (`0x1be0`)
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Format.Stage2Tables (hexValue)

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*] $(loc)?)

/-- The four bytes at `i` as `ldur w10, [x12, #2]` reads them (cursor `i - 2`). -/
theorem sl_load_rd32 (base : BitVec 64) (c : Call) (entry : State) (d : Data) (i : Nat)
    (hwf : c.WellFormed) (hi : i + 4 ≤ c.input.size + 64) :
    SepLoad32 (c.buf + BitVec.ofNat 64 i) (LiveMemory base c entry d)
      (pack32 (numRd c i).toBitVec (numRd c (i + 1)).toBitVec (numRd c (i + 2)).toBitVec
        (numRd c (i + 3)).toBitVec) := by
  have h := SimdJson.Stage2.load_pad32 base c entry d i hwf hi
  simp only [SimdJson.Stage2.NumMant.padByte_eq] at h
  exact h

theorem sl_unpack32 (a0 a1 a2 a3 : BitVec 8) :
    (BitVec.zeroExtend 64 (pack32 a0 a1 a2 a3) &&& 255#64) = a0.zeroExtend 64 ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (pack32 a0 a1 a2 a3) >>> 8 &&& 255#64)) =
      a1.zeroExtend 64 ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (pack32 a0 a1 a2 a3) >>> 16 &&& 255#64)) =
      a2.zeroExtend 64 ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (pack32 a0 a1 a2 a3) >>> 24)) =
      a3.zeroExtend 64 := by
  simp only [pack32]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- The hex table entry of the byte `u` (`ldrb wN, [x13, xN]` with `x13 = tables + 768`). -/
theorem sl_load_hex (base : BitVec 64) (c : Call) (entry : State) (d : Data) (u : UInt8) :
    SepLoad8 (c.tables + 768#64 + u.toBitVec.zeroExtend 64) (LiveMemory base c entry d)
      (BitVec.ofNat 8 (hexValue u.toNat)) := by
  have hu := u.toNat_lt
  have h := sl_load_table base c entry d (768 + u.toNat) (by
    simp [SimdJson.Format.Stage2Tables.size]; omega)
  rw [StringEsc.byteAt_hex _ hu] at h
  have ea : c.tables + 768#64 + u.toBitVec.zeroExtend 64 = c.tables + BitVec.ofNat 64 (768 + u.toNat) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
    congr 2
    apply BitVec.eq_of_toNat_eq; simp
  rw [ea]; exact h

theorem sl_hv64 (u : UInt8) : (BitVec.ofNat 8 (hexValue u.toNat)).zeroExtend 64 =
    (StringEsc.hv u).zeroExtend 64 := by
  have : hexValue u.toNat < 256 := by
    rcases StringEsc.hexValue_cases u.toNat with h | h <;> omega
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sl_hexDigit_lt (x : UInt8) (v : Nat) (hx : SimdJson.Spec.hexDigit x = some v) : v < 16 := by
  rw [StringEsc.hexDigit_eq] at hx
  split at hx
  · simp at hx
  · simp at hx; rcases StringEsc.hexValue_cases x.toNat with h | h <;> omega

theorem sl_hex4_lt (a b c d : UInt8) (u : Nat) (h : SimdJson.Spec.hex4 a b c d = some u) : u < 65536 := by
  unfold SimdJson.Spec.hex4 at h
  cases ha : SimdJson.Spec.hexDigit a with
  | none => simp [ha] at h
  | some va =>
    cases hb : SimdJson.Spec.hexDigit b with
    | none => simp [ha, hb] at h
    | some vb =>
      cases hc : SimdJson.Spec.hexDigit c with
      | none => simp [ha, hb, hc] at h
      | some vc =>
        cases hd : SimdJson.Spec.hexDigit d with
        | none => simp [ha, hb, hc, hd] at h
        | some vd =>
          simp [ha, hb, hc, hd] at h
          have := sl_hexDigit_lt _ _ ha; have := sl_hexDigit_lt _ _ hb
          have := sl_hexDigit_lt _ _ hc; have := sl_hexDigit_lt _ _ hd
          omega

theorem sl_hex4_a {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (i : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1b28#64) (hrun : S.status = .Running)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 i) (h13 : S.readReg64 .x13 = c.tables + 768#64)
    (hi : i + 6 ≤ c.input.size + 64)
    (hfail : SimdJson.Spec.hex4 (numRd c (i + 2)) (numRd c (i + 3)) (numRd c (i + 4)) (numRd c (i + 5)) = none →
      ∀ S' : State, S'.pc = base + Stage2Labels.fail → Keeps [.x2, .x3, .x9, .x10, .x15] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hok : ∀ u : Nat,
      SimdJson.Spec.hex4 (numRd c (i + 2)) (numRd c (i + 3)) (numRd c (i + 4)) (numRd c (i + 5)) = some u →
      ∀ S' : State, S'.pc = base + 0x1b68#64 → Keeps [.x2, .x3, .x9, .x10, .x15] S S' →
      S'.readReg64 .x9 = BitVec.ofNat 64 u → u < 65536 →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1b28
  have hf1 := stage2_fetch base stage2_decode_0x1b2c
  have hf2 := stage2_fetch base stage2_decode_0x1b30
  have hf3 := stage2_fetch base stage2_decode_0x1b34
  have hf4 := stage2_fetch base stage2_decode_0x1b38
  refine SepWP.step_ldur32 (ea := c.buf + BitVec.ofNat 64 (i + 2)) (wb := none) hpc hrun hf0 rfl ?_
    (sl_load_rd32 base c entry d (i + 2) hwf (by omega)) rfl ?_
  · simp only [evalAddrMode, h12]
    rw [BitVec.add_assoc, show (2#64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  simp only [applyWriteback, State.writeReg, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show i + 3 = i + 2 + 1 from rfl, show i + 4 = i + 2 + 2 from rfl, show i + 5 = i + 2 + 3 from rfl]
    at hfail hok
  generalize numRd c (i + 2) = u0 at hfail hok
  generalize numRd c (i + 2 + 1) = u1 at hfail hok
  generalize numRd c (i + 2 + 2) = u2 at hfail hok
  generalize numRd c (i + 2 + 3) = u3 at hfail hok
  have h13' : S.readReg64 (Reg.gpr 13#5) = c.tables + 768#64 := h13
  clear h12 h13 hf0
  wp_step
  wp_step
  wp_step
  wp_step
  obtain ⟨e0, e1, e2, e3⟩ := sl_unpack32 u0.toBitVec u1.toBitVec u2.toBitVec u3.toBitVec
  simp only [e0, e1, e2, e3]
  clear e0 e1 e2 e3
  have hf5 := stage2_fetch base stage2_decode_0x1b3c
  have hf6 := stage2_fetch base stage2_decode_0x1b40
  have hf7 := stage2_fetch base stage2_decode_0x1b44
  have hf8 := stage2_fetch base stage2_decode_0x1b48
  have hf9 := stage2_fetch base stage2_decode_0x1b4c
  have hf10 := stage2_fetch base stage2_decode_0x1b50
  have hf11 := stage2_fetch base stage2_decode_0x1b54
  have hf12 := stage2_fetch base stage2_decode_0x1b58
  refine step_ldrb_reg (a := c.tables + 768#64) (b := u0.toBitVec.zeroExtend 64) rfl (by simp [hrun]) hf5
    (by regs_simp [h13']) (by regs_simp []) (sl_load_hex base c entry d u0) rfl ?_
  refine step_ldrb_reg (a := c.tables + 768#64) (b := u1.toBitVec.zeroExtend 64) rfl (by simp [hrun]) hf6
    (by regs_simp [h13']) (by regs_simp []) (sl_load_hex base c entry d u1) rfl ?_
  refine step_ldrb_reg (a := c.tables + 768#64) (b := u2.toBitVec.zeroExtend 64) rfl (by simp [hrun]) hf7
    (by regs_simp [h13']) (by regs_simp []) (sl_load_hex base c entry d u2) rfl ?_
  refine step_ldrb_reg (a := c.tables + 768#64) (b := u3.toBitVec.zeroExtend 64) rfl (by simp [hrun]) hf8
    (by regs_simp [h13']) (by regs_simp []) (sl_load_hex base c entry d u3) rfl ?_
  simp only [sl_hv64]
  clear hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
  wp_step
  wp_step
  wp_step
  have hm := StringEsc.hex4_machine u0 u1 u2 u3
  generalize StringEsc.hv u0 ||| StringEsc.hv u1 ||| StringEsc.hv u2 ||| StringEsc.hv u3 = O at hm ⊢
  wp_step
  have hb7 : (BitVec.zeroExtend 64 O).getLsbD 7 = O.getLsbD 7 := by simp
  rw [hb7]
  by_cases h7 : O.getLsbD 7 = true
  · simp only [h7, beq_self_eq_true, if_true]
    exact hfail (hm.1 h7) _ (by simp [Stage2Labels.fail]) (by sl_keeps (sl_k_refl hrun))
  · have h7' : O.getLsbD 7 = false := by simpa using h7
    simp only [h7', Bool.false_eq_true, beq_iff_eq, if_false]
    have hu := hm.2 h7'
    have hf13 := stage2_fetch base stage2_decode_0x1b5c
    have hf14 := stage2_fetch base stage2_decode_0x1b60
    have hf15 := stage2_fetch base stage2_decode_0x1b64
    clear hm hb7
    wp_step
    wp_step
    wp_step
    generalize StringEsc.hv u3 ||| StringEsc.hv u2 <<< 4 ||| (StringEsc.hv u1 ||| StringEsc.hv u0 <<< 4) <<< 8
      = V at hu ⊢
    have e : BitVec.zeroExtend 64 V = BitVec.ofNat 64 V.toNat := by
      apply BitVec.eq_of_toNat_eq; simp
    exact hok V.toNat hu _ rfl (by sl_keeps (sl_k_refl hrun)) (by regs_simp [e])
      (sl_hex4_lt _ _ _ _ _ hu)


/-- The same `HEX4` in `.Lu_surrogate` (`0x1be0`). -/
theorem sl_hex4_b {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (i : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1be0#64) (hrun : S.status = .Running)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 i) (h13 : S.readReg64 .x13 = c.tables + 768#64)
    (hi : i + 6 ≤ c.input.size + 64)
    (hfail : SimdJson.Spec.hex4 (numRd c (i + 2)) (numRd c (i + 3)) (numRd c (i + 4)) (numRd c (i + 5)) = none →
      ∀ S' : State, S'.pc = base + Stage2Labels.fail → Keeps [.x2, .x3, .x9, .x10, .x15] S S' →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hok : ∀ u : Nat,
      SimdJson.Spec.hex4 (numRd c (i + 2)) (numRd c (i + 3)) (numRd c (i + 4)) (numRd c (i + 5)) = some u →
      ∀ S' : State, S'.pc = base + 0x1c20#64 → Keeps [.x2, .x3, .x9, .x10, .x15] S S' →
      S'.readReg64 .x9 = BitVec.ofNat 64 u → u < 65536 →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1be0
  have hf1 := stage2_fetch base stage2_decode_0x1be4
  have hf2 := stage2_fetch base stage2_decode_0x1be8
  have hf3 := stage2_fetch base stage2_decode_0x1bec
  have hf4 := stage2_fetch base stage2_decode_0x1bf0
  refine SepWP.step_ldur32 (ea := c.buf + BitVec.ofNat 64 (i + 2)) (wb := none) hpc hrun hf0 rfl ?_
    (sl_load_rd32 base c entry d (i + 2) hwf (by omega)) rfl ?_
  · simp only [evalAddrMode, h12]
    rw [BitVec.add_assoc, show (2#64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  simp only [applyWriteback, State.writeReg, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show i + 3 = i + 2 + 1 from rfl, show i + 4 = i + 2 + 2 from rfl, show i + 5 = i + 2 + 3 from rfl]
    at hfail hok
  generalize numRd c (i + 2) = u0 at hfail hok
  generalize numRd c (i + 2 + 1) = u1 at hfail hok
  generalize numRd c (i + 2 + 2) = u2 at hfail hok
  generalize numRd c (i + 2 + 3) = u3 at hfail hok
  have h13' : S.readReg64 (Reg.gpr 13#5) = c.tables + 768#64 := h13
  clear h12 h13 hf0
  wp_step
  wp_step
  wp_step
  wp_step
  obtain ⟨e0, e1, e2, e3⟩ := sl_unpack32 u0.toBitVec u1.toBitVec u2.toBitVec u3.toBitVec
  simp only [e0, e1, e2, e3]
  clear e0 e1 e2 e3
  have hf5 := stage2_fetch base stage2_decode_0x1bf4
  have hf6 := stage2_fetch base stage2_decode_0x1bf8
  have hf7 := stage2_fetch base stage2_decode_0x1bfc
  have hf8 := stage2_fetch base stage2_decode_0x1c00
  have hf9 := stage2_fetch base stage2_decode_0x1c04
  have hf10 := stage2_fetch base stage2_decode_0x1c08
  have hf11 := stage2_fetch base stage2_decode_0x1c0c
  have hf12 := stage2_fetch base stage2_decode_0x1c10
  refine step_ldrb_reg (a := c.tables + 768#64) (b := u0.toBitVec.zeroExtend 64) rfl (by simp [hrun]) hf5
    (by regs_simp [h13']) (by regs_simp []) (sl_load_hex base c entry d u0) rfl ?_
  refine step_ldrb_reg (a := c.tables + 768#64) (b := u1.toBitVec.zeroExtend 64) rfl (by simp [hrun]) hf6
    (by regs_simp [h13']) (by regs_simp []) (sl_load_hex base c entry d u1) rfl ?_
  refine step_ldrb_reg (a := c.tables + 768#64) (b := u2.toBitVec.zeroExtend 64) rfl (by simp [hrun]) hf7
    (by regs_simp [h13']) (by regs_simp []) (sl_load_hex base c entry d u2) rfl ?_
  refine step_ldrb_reg (a := c.tables + 768#64) (b := u3.toBitVec.zeroExtend 64) rfl (by simp [hrun]) hf8
    (by regs_simp [h13']) (by regs_simp []) (sl_load_hex base c entry d u3) rfl ?_
  simp only [sl_hv64]
  clear hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8
  wp_step
  wp_step
  wp_step
  have hm := StringEsc.hex4_machine u0 u1 u2 u3
  generalize StringEsc.hv u0 ||| StringEsc.hv u1 ||| StringEsc.hv u2 ||| StringEsc.hv u3 = O at hm ⊢
  wp_step
  have hb7 : (BitVec.zeroExtend 64 O).getLsbD 7 = O.getLsbD 7 := by simp
  rw [hb7]
  by_cases h7 : O.getLsbD 7 = true
  · simp only [h7, beq_self_eq_true, if_true]
    exact hfail (hm.1 h7) _ (by simp [Stage2Labels.fail]) (by sl_keeps (sl_k_refl hrun))
  · have h7' : O.getLsbD 7 = false := by simpa using h7
    simp only [h7', Bool.false_eq_true, beq_iff_eq, if_false]
    have hu := hm.2 h7'
    have hf13 := stage2_fetch base stage2_decode_0x1c14
    have hf14 := stage2_fetch base stage2_decode_0x1c18
    have hf15 := stage2_fetch base stage2_decode_0x1c1c
    clear hm hb7
    wp_step
    wp_step
    wp_step
    generalize StringEsc.hv u3 ||| StringEsc.hv u2 <<< 4 ||| (StringEsc.hv u1 ||| StringEsc.hv u0 <<< 4) <<< 8
      = V at hu ⊢
    have e : BitVec.zeroExtend 64 V = BitVec.ofNat 64 V.toNat := by
      apply BitVec.eq_of_toNat_eq; simp
    exact hok V.toNat hu _ rfl (by sl_keeps (sl_k_refl hrun)) (by regs_simp [e])
      (sl_hex4_lt _ _ _ _ _ hu)

end SimdJson.Stage2
