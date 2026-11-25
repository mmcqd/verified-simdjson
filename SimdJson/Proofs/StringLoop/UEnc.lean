import SimdJson.Proofs.StringLoop.Look

/-!
# The escape loop: the UTF-8 stores of `.Lu_u_loop`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Spec (utf8Encode)

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*] $(loc)?)

theorem sl_enc_of_map (enc : List UInt8) (l : List (BitVec 8)) (h : enc.map UInt8.toBitVec = l) :
    ∀ t (ht : t < enc.length), (enc[t]).toBitVec = l.getD t 0#8 := by
  intro t ht
  subst h
  simp [List.getD_eq_getElem?_getD, ht]

theorem sl_unpack_getD {w : Nat} (n : Nat) (v : BitVec w) (t : Nat) (ht : t < n) :
    (ByteSlice.unpackLE n v).getD t 0#8 = v.extractLsb' (8 * t) 8 := by
  simp [ByteSlice.unpackLE, List.getD_eq_getElem?_getD, ht]

/-- The 3-byte case (`0x1b84`): `str w10, [x14]; add x14, x14, #3`. -/
theorem sl_u3 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (D : Data) (S : State) (u dst : Nat)
    (hpc : S.pc = base + 0x1b84#64) (hrun : S.status = .Running)
    (h9 : S.readReg64 .x9 = BitVec.ofNat 64 u) (h14 : S.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 dst)
    (hu1 : 0x800 ≤ u) (hu2 : u < 0x10000) (hroom : dst + 4 ≤ D.str.length)
    (hk : ∀ (D' : Data) (S' : State), sl_Ext D D' dst (utf8Encode u) → (utf8Encode u).length = 3 →
      S'.pc = base + 0x1bac#64 → Keeps [.x2, .x3, .x10, .x14, .x15] S S' →
      S'.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (dst + 3) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry D') post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry D) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1b84
  have hf1 := stage2_fetch base stage2_decode_0x1b88
  have hf2 := stage2_fetch base stage2_decode_0x1b8c
  have hf3 := stage2_fetch base stage2_decode_0x1b90
  have hf4 := stage2_fetch base stage2_decode_0x1b94
  have hf5 := stage2_fetch base stage2_decode_0x1b98
  have hf6 := stage2_fetch base stage2_decode_0x1b9c
  have hf7 := stage2_fetch base stage2_decode_0x1ba0
  have hf8 := stage2_fetch base stage2_decode_0x1ba4
  have hf9 := stage2_fetch base stage2_decode_0x1ba8
  have h9' : S.readReg64 (Reg.gpr 9#5) = BitVec.ofNat 64 u := h9
  have h14' : S.readReg64 (Reg.gpr 14#5) = c.strbuf + BitVec.ofNat 64 dst := h14
  clear h9 h14
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  have hcp : BitVec.ofNat 64 u = (BitVec.ofNat 32 u).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hcpn : (BitVec.ofNat 32 u).toNat = u := by simp; omega
  rw [hcp]
  generalize BitVec.ofNat 32 u = cp at hcpn
  subst hcpn
  have henc := StringEsc.utf8_3 cp hu1 hu2
  generalize hV : (cp >>> 12 ||| 0xe0#32 ||| (cp >>> 6 &&& 0x3f#32 ||| 0x80#32) <<< 8 |||
      (cp &&& 0x3f#32 ||| 0x80#32) <<< 16) = V at henc
  refine SepWP.step_str32 (wb := none) (pc := base + 0x1ba4#64) rfl (by simp [hrun]) hf8 rfl
    (by simp only [evalAddrMode]; regs_simp [h14']; simp) ?_ (store32_str base c entry D dst V hroom) rfl ?_
  · rw [Arm64.State.readReg32]; regs_simp []; rw [← hV]; bv_decide
  intro mem
  simp only [applyWriteback, BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  have hlen : (utf8Encode cp.toNat).length = 3 := by
    have := congrArg List.length henc; simpa [ByteSlice.unpackLE] using this
  refine hk _ _ (sl_ext_write32 D dst _ V (fun t ht => by
      rw [sl_enc_of_map _ _ henc t ht, List.getD_eq_getElem?_getD, List.getElem?_take,
        if_pos (by omega), ← List.getD_eq_getElem?_getD, sl_unpack_getD 4 V t (by omega)]) (by omega) hroom)
    hlen rfl (by sl_keeps (sl_k_refl hrun)) ?_
  regs_simp [h14']
  rw [BitVec.add_assoc, show (3#64) = BitVec.ofNat 64 3 from rfl, ← BitVec.ofNat_add]

theorem sl_ext_w8 (D : Data) (dst : Nat) (enc : List UInt8) (v : BitVec 8)
    (h : enc.map UInt8.toBitVec = [v]) (hd : dst < D.str.length) :
    sl_Ext D { D with str := ByteSlice.write8 D.str dst v } dst enc := by
  match enc, h with
  | [u], h => simp at h; exact sl_ext_write8 D dst u v h.symm hd

theorem sl_ext_w8x2 (D : Data) (dst : Nat) (enc : List UInt8) (v0 v1 : BitVec 8)
    (h : enc.map UInt8.toBitVec = [v0, v1]) (hd : dst + 2 ≤ D.str.length) :
    sl_Ext D { D with str := ByteSlice.write8 (ByteSlice.write8 D.str dst v0) (dst + 1) v1 } dst enc := by
  match enc, h with
  | [u0, u1], h => simp at h; exact sl_ext_write8x2 D dst u0 u1 v0 v1 h.1.symm h.2.symm hd

/-- `.Lu_utf8_1or2` (`0x1c84`): one byte (`strb w9, [x14], #1`) or two (`strh w10, [x14], #2`). -/
theorem sl_u12 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (D : Data) (S : State) (u dst : Nat)
    (hpc : S.pc = base + 0x1c84#64) (hrun : S.status = .Running)
    (h9 : S.readReg64 .x9 = BitVec.ofNat 64 u) (h14 : S.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 dst)
    (hu : u < 0x800) (hroom : dst + 4 ≤ D.str.length)
    (hk1 : ∀ (D' : Data) (S' : State), sl_Ext D D' dst (utf8Encode u) → (utf8Encode u).length = 1 →
      S'.pc = base + 0x1c90#64 → Keeps [.x2, .x3, .x10, .x14, .x15] S S' →
      S'.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (dst + 1) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry D') post)
    (hk2 : ∀ (D' : Data) (S' : State), sl_Ext D D' dst (utf8Encode u) → (utf8Encode u).length = 2 →
      S'.pc = base + 0x1cbc#64 → Keeps [.x2, .x3, .x10, .x14, .x15] S S' →
      S'.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (dst + 2) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry D') post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry D) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1c84
  have hf1 := stage2_fetch base stage2_decode_0x1c88
  have hf2 := stage2_fetch base stage2_decode_0x1c8c
  have hf3 := stage2_fetch base stage2_decode_0x1ca4
  have hf4 := stage2_fetch base stage2_decode_0x1ca8
  have hf5 := stage2_fetch base stage2_decode_0x1cac
  have hf6 := stage2_fetch base stage2_decode_0x1cb0
  have hf7 := stage2_fetch base stage2_decode_0x1cb4
  have hf8 := stage2_fetch base stage2_decode_0x1cb8
  have hcp : BitVec.ofNat 64 u = (BitVec.ofNat 32 u).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hcpn : (BitVec.ofNat 32 u).toNat = u := by simp; omega
  have h9' : S.readReg64 (Reg.gpr 9#5) = (BitVec.ofNat 32 u).zeroExtend 64 := by rw [← hcp]; exact h9
  have h14' : S.readReg64 (Reg.gpr 14#5) = c.strbuf + BitVec.ofNat 64 dst := h14
  clear h9 h14 hcp
  generalize BitVec.ofNat 32 u = cp at hcpn h9'
  subst hcpn
  wp_step
  wp_step
  have hule : (128#32).ule cp = decide (0x80 ≤ cp.toNat) := by simp [BitVec.ule]
  rw [hule]
  by_cases hc : 0x80 ≤ cp.toNat
  · rw [if_pos (by simp [hc])]
    have henc := StringEsc.utf8_2 cp hc hu
    generalize hW : ((cp >>> 6) ||| 0xc0#32) ||| ((cp &&& 0x3f#32) ||| 0x80#32) <<< 8 = W at henc
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    have e1 : c.strbuf + BitVec.ofNat 64 dst + 1#64 = c.strbuf + BitVec.ofNat 64 (dst + 1) := by
      rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    refine SepWP.step_strh_bytes (pc := base + 0x1cb8#64)
      (wb := some (Reg.gpr 14#5, c.strbuf + BitVec.ofNat 64 dst + 2#64)) rfl (by simp [hrun]) hf8 rfl
      (by simp only [evalAddrMode]; regs_simp [h14']) e1
      (v0 := W.extractLsb' 0 8) (v1 := W.extractLsb' 8 8)
      (by rw [Arm64.State.readReg32]; regs_simp [h9']; rw [← hW]; bv_decide)
      (by rw [Arm64.State.readReg32]; regs_simp [h9']; rw [← hW]; bv_decide)
      (store8_str base c entry D dst _ (by omega))
      (store8_str base c entry _ (dst + 1) _ (by
        simp [ByteSlice.write8_length _ _ _ (show dst < D.str.length by omega)]; omega))
      rfl ?_
    intro mem
    simp only [applyWriteback, BitVec.add_assoc, BitVec.reduceAdd]
    have henc' : (utf8Encode cp.toNat).map UInt8.toBitVec = [W.extractLsb' 0 8, W.extractLsb' 8 8] := by
      rw [henc]; rfl
    refine hk2 _ _ (sl_ext_w8x2 D dst _ _ _ henc' (by omega)) (by simpa using congrArg List.length henc')
      rfl (by sl_keeps (sl_k_refl hrun)) ?_
    regs_simp [h14']
    rw [show (2#64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  · rw [if_neg (by simp [hc])]
    have henc := StringEsc.utf8_1 cp (by omega)
    refine SepWP.step_str8 (pc := base + 0x1c8c#64)
      (wb := some (Reg.gpr 14#5, c.strbuf + BitVec.ofNat 64 dst + 1#64)) rfl (by simp [hrun]) hf2 rfl
      (by simp only [evalAddrMode]; regs_simp [h14']) ?_
      (store8_str base c entry D dst (cp.setWidth 8) (by omega)) rfl ?_
    · rw [Arm64.State.readReg32]; regs_simp [h9']; bv_decide
    intro mem
    simp only [applyWriteback, BitVec.add_assoc, BitVec.reduceAdd]
    refine hk1 _ _ (sl_ext_w8 D dst _ _ henc (by omega)) (by simpa using congrArg List.length henc) ?_
      ?_ ?_
    · rfl
    · exact sl_k_mem (sl_k_pc (sl_k_w (sl_k_pc (sl_k_ps (sl_k_refl hrun))) (by simp)))
    regs_simp [h14']
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

end SimdJson.Stage2
