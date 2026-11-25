import SimdJson.Proofs.StringLoop.CopyLoop
import SimdJson.Proofs.StrInline.Mem

/-!
# The escape loop: the last block of a segment copy, and the head of `.Lu_seg`

```
7:  add  x13, sp, #368          // 0x1a54
    sub  x13, x13, x10
    ldp  q2, q3, [x13]          // the mask from 32 - r: r zero bytes, then 0x20s
    orr  v0.16b, v0.16b, v2.16b
    orr  v1.16b, v1.16b, v3.16b
    umin v25.16b, v25.16b, v0.16b
    umin v25.16b, v25.16b, v1.16b
```
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (lane8)

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*] $(loc)?)

local macro "rregs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    ProofLib.State.readReg64_writeVReg128, Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false,
    false_or, or_self, $ts,*])

theorem sl_or_zero (x : BitVec 8) : x ||| 0x00#8 = x := by bv_decide
theorem sl_or_20 (x : BitVec 8) : ¬ (x ||| 0x20#8).toNat < 0x20 := by
  intro h
  have : (x ||| 0x20#8) < 0x20#8 := BitVec.lt_def.mpr h
  bv_decide

theorem sl_low_or_mask (ib : List (BitVec 8)) (off o : Nat) (ho : o + 16 ≤ 64) :
    Low (vec16 ib off ||| vec16 maskBytes o) ↔
      ∃ u, u < 16 ∧ o + u < 32 ∧ (ib.getD (off + u) 0#8).toNat < 0x20 := by
  unfold Low
  simp only [SimdJson.Proofs.NeonSteps.lane8_or, lane8_vec16]
  constructor
  · rintro ⟨i, hi⟩
    rw [maskBytes_getD _ (by omega)] at hi
    split at hi
    · rw [sl_or_zero] at hi; exact ⟨i.val, i.isLt, by omega, hi⟩
    · exact absurd hi (sl_or_20 _)
  · rintro ⟨u, hu, ho', h⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    rw [maskBytes_getD _ (by simp; omega), if_pos (by simp; omega), sl_or_zero]
    exact h

theorem sl_low_tail (V : BitVec 128) (ib : List (BitVec 8)) (off r : Nat) (hr : r ≤ 32) :
    Low (umin16 (umin16 V (vec16 ib off ||| vec16 maskBytes (32 - r)))
        (vec16 ib (off + 16) ||| vec16 maskBytes (32 - r + 16))) ↔
      Low V ∨ ∃ u, u < r ∧ (ib.getD (off + u) 0#8).toNat < 0x20 := by
  rw [low_umin16, low_umin16, sl_low_or_mask _ _ _ (by omega), sl_low_or_mask _ _ _ (by omega)]
  constructor
  · rintro ((h | ⟨u, hu, h1, h2⟩) | ⟨u, hu, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, by omega, h2⟩
    · exact Or.inr ⟨u + 16, by omega, by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h2⟩
  · rintro (h | ⟨u, hu, h⟩)
    · exact Or.inl (Or.inl h)
    · by_cases h16 : u < 16
      · exact Or.inl (Or.inr ⟨u, h16, by omega, h⟩)
      · exact Or.inr ⟨u - 16, by omega, by omega, by
          rw [show off + 16 + (u - 16) = off + u by omega]; exact h⟩

/-- **The last block** (`0x1a54`): `x10 = r - 32` for the `r ∈ [1, 32]` bytes of the segment in
    `v0`, `v1`; folds them (masked) into `v25`. -/
theorem sl_copy_tail {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (D : Data) (S : State) (ib : List (BitVec 8))
    (off r : Nat) (hpc : S.pc = base + 0x1a54#64) (hrun : S.status = .Running)
    (hsp : S.sp = entry.sp - 432#64) (hr : r ≤ 32)
    (h10 : S.readReg64 .x10 = BitVec.ofNat 64 r - 32#64)
    (h0 : S.readVReg128 0#5 = vec16 ib off) (h1 : S.readVReg128 1#5 = vec16 ib (off + 16))
    (hk : ∀ S' : State, S'.pc = base + 0x1a70#64 → KeepsV [.x13] [0#5, 1#5, 2#5, 3#5, 25#5] S S' →
      (Low (S'.readVReg128 25#5) ↔ Low (S.readVReg128 25#5) ∨
        ∃ u, u < r ∧ (ib.getD (off + u) 0#8).toNat < 0x20) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry D) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry D) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1a54
  have hf1 := stage2_fetch base stage2_decode_0x1a58
  have hf2 := stage2_fetch base stage2_decode_0x1a5c
  have hf3 := stage2_fetch base stage2_decode_0x1a60
  have hf4 := stage2_fetch base stage2_decode_0x1a64
  have hf5 := stage2_fetch base stage2_decode_0x1a68
  have hf6 := stage2_fetch base stage2_decode_0x1a6c
  have h10' : S.readReg64 (Reg.gpr 10#5) = BitVec.ofNat 64 r - 32#64 := h10
  wp_step
  wp_step
  have ea : entry.sp - 64#64 - (BitVec.ofNat 64 r - 32#64) =
      entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 (32 - r) := by
    have h1 : (BitVec.ofNat 64 r).toNat = r := by simp; omega
    have h2 : (BitVec.ofNat 64 (32 - r)).toNat = 32 - r := by simp; omega
    bv_omega
  have e8 : ∀ k : Nat, entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 (32 - r + k) + 8#64 =
      entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 (32 - r + k + 8) := by
    intro k; rw [BitVec.add_assoc (entry.sp - 432#64 + 368#64), show (8#64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add]
  have e16 : entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 (32 - r) + 16#64 =
      entry.sp - 432#64 + 368#64 + BitVec.ofNat 64 (32 - r + 16) := by
    rw [BitVec.add_assoc (entry.sp - 432#64 + 368#64), show (16#64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add]
  have e8' := e8 0
  simp only [Nat.add_zero] at e8'
  refine SepWP.step_ldpSimd128 (wb := none) (by simp) (by simp [hrun]) hf2
    (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (by simp only [evalAddrMode]; rregs []; rw [ea]; simp) e8' e16 (e8 16)
    (load_mask64 base c entry D (32 - r) (by omega)) (load_mask64 base c entry D _ (by omega))
    (load_mask64 base c entry D _ (by omega)) (load_mask64 base c entry D _ (by omega)) rfl ?_
  rw [← vec16_eq_readLE, show 32 - r + 16 + 8 = (32 - r + 16) + 8 from rfl, ← vec16_eq_readLE]
  clear ea e8 e16 e8' h10' h10
  simp only [applyWriteback, BitVec.add_assoc, BitVec.reduceAdd]
  refine SimdJson.Proofs.NeonSteps.step_orr16 (by simp) (by simp [hrun]) hf3 rfl ?_
  refine SimdJson.Proofs.NeonSteps.step_orr16 (by simp) (by simp [hrun]) hf4 rfl ?_
  refine step_umin16 (by simp) (by simp [hrun]) hf5 rfl ?_
  refine step_umin16 (by simp) (by simp [hrun]) hf6 rfl ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine hk _ (by simp) (by sl_keepsv (sl_kv_refl hrun)) ?_
  simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_writeVReg128,
    ProofLib.State.readVReg128_writeReg64]
  simp (config := {decide := true}) only [↓reduceIte, h0, h1]
  exact sl_low_tail _ ib off r hr

theorem sl_ult_buf (b : BitVec 64) (x y : Nat) (hx : b.toNat + x < 2 ^ 64) (hy : b.toNat + y < 2 ^ 64) :
    (b + BitVec.ofNat 64 x).ult (b + BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (a := y) (by omega),
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  simp

theorem sl_ule_buf (b : BitVec 64) (x y : Nat) (hx : b.toNat + x < 2 ^ 64) (hy : b.toNat + y < 2 ^ 64) :
    (b + BitVec.ofNat 64 x).ule (b + BitVec.ofNat 64 y) = decide (x ≤ y) := by
  simp only [BitVec.ule, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (a := y) (by omega),
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  simp

theorem sl_sub_buf (b : BitVec 64) (x y : Nat) (hx : b.toNat + x < 2 ^ 64) :
    (b + BitVec.ofNat 64 x) - (b + BitVec.ofNat 64 y) = BitVec.ofNat 64 (x - y) ∨ x < y := by
  by_cases h : y ≤ x
  · left
    rw [show x = y + (x - y) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    rw [show y + (x - y) - y = x - y by omega]
    bv_omega
  · right; omega

/-- **The head of `.Lu_seg`** (`0x1a14`): copy up to `e = min x8 q`, from the cursor `i`. -/
theorem sl_seg_head {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (S : State) (B q i o : Nat)
    (hpc : S.pc = base + 0x1a14#64) (hrun : S.status = .Running) (hwf : c.WellFormed)
    (h0 : S.readReg64 .x0 = c.buf) (h8 : S.readReg64 .x8 = BitVec.ofNat 64 B)
    (h11 : S.readReg64 .x11 = c.buf + BitVec.ofNat 64 q)
    (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 i)
    (h14 : S.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 o)
    (hB : B ≤ c.input.size + 127) (hq : q < c.input.size) (hi : i ≤ q)
    (hskip : min B q ≤ i → ∀ S' : State, S'.pc = base + 0x1a70#64 → Keeps [.x10, .x15] S S' →
      SepWP (machineCode base) target_pc S' P post)
    (hcopy : i < min B q → ∀ S' : State, S'.pc = base + 0x1a38#64 →
      Keeps [.x2, .x3, .x10, .x12, .x14, .x15] S S' →
      S'.readReg64 .x2 = c.buf + BitVec.ofNat 64 i → S'.readReg64 .x3 = c.strbuf + BitVec.ofNat 64 o →
      S'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (min B q) →
      S'.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (o + (min B q - i)) →
      S'.readReg64 .x10 = BitVec.ofNat 64 (min B q - i) →
      SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf0 := stage2_fetch base stage2_decode_0x1a14
  have hf1 := stage2_fetch base stage2_decode_0x1a18
  have hf2 := stage2_fetch base stage2_decode_0x1a1c
  have hf3 := stage2_fetch base stage2_decode_0x1a20
  have hf4 := stage2_fetch base stage2_decode_0x1a24
  have hf5 := stage2_fetch base stage2_decode_0x1a28
  have hf6 := stage2_fetch base stage2_decode_0x1a2c
  have hf7 := stage2_fetch base stage2_decode_0x1a30
  have hf8 := stage2_fetch base stage2_decode_0x1a34
  have hnw := hwf.input_no_wrap
  have hsz := hwf.size_lt_2GiB
  have hb := c.buf.isLt
  have h0' : S.readReg64 (Reg.gpr 0#5) = c.buf := h0
  have h8' : S.readReg64 (Reg.gpr 8#5) = BitVec.ofNat 64 B := h8
  have h11' : S.readReg64 (Reg.gpr 11#5) = c.buf + BitVec.ofNat 64 q := h11
  have h12' : S.readReg64 (Reg.gpr 12#5) = c.buf + BitVec.ofNat 64 i := h12
  have h14' : S.readReg64 (Reg.gpr 14#5) = c.strbuf + BitVec.ofNat 64 o := h14
  have hlt := sl_ult_buf c.buf B q (by omega) (by omega)
  have hle := sl_ule_buf c.buf (min B q) i (by omega) (by omega)
  have hsub := sl_sub_buf c.buf (min B q) i (by omega)
  have hsel : (if (c.buf + BitVec.ofNat 64 B).ult (c.buf + BitVec.ofNat 64 q) = true then
      c.buf + BitVec.ofNat 64 B else c.buf + BitVec.ofNat 64 q) = c.buf + BitVec.ofNat 64 (min B q) := by
    rw [hlt]; by_cases h : B < q
    · rw [if_pos (by simp [h]), Nat.min_eq_left (by omega)]
    · rw [if_neg (by simp [h]), Nat.min_eq_right (by omega)]
  clear h0 h8 h11 h12 h14 hnw hsz hb hlt
  wp_step
  wp_step
  wp_step
  clear hsel
  wp_step
  have hsub' : i < min B q → c.buf + BitVec.ofNat 64 (min B q) - (c.buf + BitVec.ofNat 64 i) =
      BitVec.ofNat 64 (min B q - i) := fun h => by
    rcases hsub with h' | h'
    · exact h'
    · omega
  clear hsub
  wp_step
  by_cases hc : min B q ≤ i
  · rw [if_pos (by simp [hc])]
    exact hskip hc _ (by simp) (by sl_keeps (sl_k_refl hrun))
  · rw [if_neg (by simp [hc])]
    have hlt : i < min B q := by omega
    rw [hsub' hlt]
    clear hsub' hle
    wp_step
    wp_step
    wp_step
    wp_step
    have e14 : c.strbuf + BitVec.ofNat 64 o + BitVec.ofNat 64 (min B q - i) =
        c.strbuf + BitVec.ofNat 64 (o + (min B q - i)) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
    refine hcopy hlt _ (by simp) (by sl_keeps (sl_k_refl hrun)) (by regs_simp []) (by regs_simp [])
      (by regs_simp []) (by regs_simp [e14]) (by regs_simp [])

end SimdJson.Stage2
