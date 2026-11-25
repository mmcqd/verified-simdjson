import SimdJson.Proofs.StringLoop.UEnc

/-!
# The escape loop: the code-unit dispatch after `HEX4` and `.Lu_surrogate`
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Spec (utf8Encode)
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Model.Stage2 (isBsU)

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? :
    tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*] $(loc)?)

/-- `add x12, x12, #6`, then the surrogate / one-or-two / three-byte dispatch (`0x1b68`). -/
theorem sl_udisp {target_pc : BitVec 64} {P : SepProp} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (S : State) (u i : Nat)
    (hpc : S.pc = base + 0x1b68#64) (hrun : S.status = .Running)
    (h9 : S.readReg64 .x9 = BitVec.ofNat 64 u) (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 i)
    (hu : u < 65536)
    (hsur : 0xD800 ≤ u → u < 0xE000 → ∀ S' : State, S'.pc = base + 0x1bc0#64 →
      Keeps [.x10, .x12] S S' → S'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (i + 6) →
      S'.readReg64 .x10 = BitVec.ofNat 64 (u - 0xD800) → SepWP (machineCode base) target_pc S' P post)
    (h12' : u < 0x800 → ∀ S' : State, S'.pc = base + 0x1c84#64 →
      Keeps [.x10, .x12] S S' → S'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (i + 6) →
      SepWP (machineCode base) target_pc S' P post)
    (h3 : 0x800 ≤ u → ¬ (0xD800 ≤ u ∧ u < 0xE000) → ∀ S' : State, S'.pc = base + 0x1b84#64 →
      Keeps [.x10, .x12] S S' → S'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (i + 6) →
      SepWP (machineCode base) target_pc S' P post) :
    SepWP (machineCode base) target_pc S P post := by
  have hf0 := stage2_fetch base stage2_decode_0x1b68
  have hf1 := stage2_fetch base stage2_decode_0x1b6c
  have hf2 := stage2_fetch base stage2_decode_0x1b70
  have hf3 := stage2_fetch base stage2_decode_0x1b74
  have hf4 := stage2_fetch base stage2_decode_0x1b78
  have hf5 := stage2_fetch base stage2_decode_0x1b7c
  have hf6 := stage2_fetch base stage2_decode_0x1b80
  have hcp : BitVec.ofNat 64 u = (BitVec.ofNat 32 u).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hcpn : (BitVec.ofNat 32 u).toNat = u := by simp; omega
  have h9' : S.readReg64 (Reg.gpr 9#5) = (BitVec.ofNat 32 u).zeroExtend 64 := by rw [← hcp]; exact h9
  have h12'' : S.readReg64 (Reg.gpr 12#5) = c.buf + BitVec.ofNat 64 i := h12
  have e6 : c.buf + BitVec.ofNat 64 i + 6#64 = c.buf + BitVec.ofNat 64 (i + 6) := by
    rw [BitVec.add_assoc, show (6#64) = BitVec.ofNat 64 6 from rfl, ← BitVec.ofNat_add]
  have e10 : 0xD800 ≤ u → ((BitVec.ofNat 32 u - 55296#32).zeroExtend 64 : BitVec 64) =
      BitVec.ofNat 64 (u - 0xD800) := by
    intro h; apply BitVec.eq_of_toNat_eq; simp; omega
  clear h9 h12 hcp
  generalize BitVec.ofNat 32 u = cp at hcpn h9' e10
  subst hcpn
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  have hlt : (cp - 55296#32).ult 2048#32 = decide (0xD800 ≤ cp.toNat ∧ cp.toNat < 0xE000) := by
    have := cp.isLt
    rw [Bool.eq_iff_iff]; simp only [BitVec.ult, decide_eq_true_eq]; constructor
    · intro h; bv_omega
    · intro h; bv_omega
  rw [hlt]
  by_cases hs : 0xD800 ≤ cp.toNat ∧ cp.toNat < 0xE000
  · rw [if_pos (by simp [hs])]
    exact hsur hs.1 hs.2 _ rfl (by sl_keeps (sl_k_refl hrun)) (by regs_simp [])
      (by regs_simp [e10 hs.1])
  · rw [if_neg (by simp [hs])]
    wp_step
    wp_step
    have hlt2 : cp.ult 2048#32 = decide (cp.toNat < 0x800) := by simp [BitVec.ult]
    rw [hlt2]
    by_cases h8 : cp.toNat < 0x800
    · rw [if_pos (by simp [h8])]
      exact h12' h8 _ rfl (by sl_keeps (sl_k_refl hrun)) (by regs_simp [])
    · rw [if_neg (by simp [h8])]
      exact h3 (by omega) hs _ rfl (by sl_keeps (sl_k_refl hrun)) (by regs_simp [])

theorem sl_trunc_shl10 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 w <<< 10) = w <<< 10 := by
  bv_decide

/-- `.Lu_surrogate` (`0x1bc0`): a high surrogate `0xD800 + h` must be followed by `\u`; keeps
    `h << 10` in `s2`. -/
theorem sl_sur {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (S : State) (h j : Nat) (hwf : c.WellFormed)
    (hpc : S.pc = base + 0x1bc0#64) (hrun : S.status = .Running)
    (h10 : S.readReg64 .x10 = BitVec.ofNat 64 h) (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 j)
    (hh : h < 0x800) (hj : j + 2 ≤ c.input.size + 64)
    (hfail : (0x400 ≤ h ∨ isBsU (numRd c) j = false) → ∀ S' : State, S'.pc = base + Stage2Labels.fail →
      KeepsV [.x9, .x15] [2#5] S S' → SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post)
    (hok : h < 0x400 → isBsU (numRd c) j = true → ∀ S' : State, S'.pc = base + 0x1be0#64 →
      KeepsV [.x9, .x15] [2#5] S S' →
      S'.readVReg128 2#5 = ((BitVec.ofNat 32 h) <<< 10).zeroExtend 128 →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry d) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1bc0
  have hf1 := stage2_fetch base stage2_decode_0x1bc4
  have hf2 := stage2_fetch base stage2_decode_0x1bc8
  have hf3 := stage2_fetch base stage2_decode_0x1bcc
  have hf4 := stage2_fetch base stage2_decode_0x1bd0
  have hf5 := stage2_fetch base stage2_decode_0x1bd4
  have hf6 := stage2_fetch base stage2_decode_0x1bd8
  have hf7 := stage2_fetch base stage2_decode_0x1bdc
  have hcp : BitVec.ofNat 64 h = (BitVec.ofNat 32 h).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hcpn : (BitVec.ofNat 32 h).toNat = h := by simp; omega
  have h10' : S.readReg64 (Reg.gpr 10#5) = (BitVec.ofNat 32 h).zeroExtend 64 := by rw [← hcp]; exact h10
  have h12' : S.readReg64 (Reg.gpr 12#5) = c.buf + BitVec.ofNat 64 j := h12
  clear h10 hcp
  generalize hw : BitVec.ofNat 32 h = w at hcpn h10' hok
  wp_step
  wp_step
  have hule : (1024#32).ule w = decide (0x400 ≤ h) := by simp [BitVec.ule, hcpn]
  rw [hule]
  by_cases hc : 0x400 ≤ h
  · rw [if_pos (by simp [hc])]
    exact hfail (Or.inl hc) _ (by simp [Stage2Labels.fail]) (sl_kv_of_k (sl_k_pc (sl_k_ps (sl_k_refl hrun))))
  · rw [if_neg (by simp [hc])]
    refine SepWP.step_ldrh_bytes (ea := c.buf + BitVec.ofNat 64 j) (ea1 := c.buf + BitVec.ofNat 64 (j + 1))
      (wb := none) (pc := base + 0x1bc8#64) rfl (by simp [hrun]) hf2 rfl
      (by simp only [evalAddrMode]; regs_simp [h12']; simp)
      (by rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add])
      (SimdJson.Stage2.NumMant.load_pad8 base c entry d j hwf (by omega))
      (SimdJson.Stage2.NumMant.load_pad8 base c entry d (j + 1) hwf (by omega)) rfl ?_
    simp only [applyWriteback, State.writeReg, BitVec.add_assoc, BitVec.reduceAdd]
    have hb := sl_bsu_bv (numRd c j) (numRd c (j + 1))
    unfold isBsU at hfail hok
    generalize numRd c j = u0 at hb hfail hok
    generalize numRd c (j + 1) = u1 at hb hfail hok
    clear h12' hf0 hf1 hf2 hule
    wp_step
    wp_step
    wp_step
    simp only [bne, hb]
    by_cases hu : (u0 == 0x5c && u1 == 0x75) = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, if_false]
      wp_step
      wp_step
      rw [sl_trunc_shl10]
      refine hok (by omega) hu _ rfl ?_ ?_
      · exact sl_kv_pc (sl_kv_ps (sl_kv_v (sl_kv_w (sl_kv_w (sl_kv_refl hrun) (by simp)) (by simp)) (by decide)))
      · simp [ProofLib.State.readVReg128_writeVReg128]
    · have hu' : (u0 == 0x5c && u1 == 0x75) = false := by simpa using hu
      simp only [hu', Bool.not_false, if_true]
      exact hfail (Or.inr hu') _ (by simp [Stage2Labels.fail])
        (sl_kv_of_k (sl_k_pc (sl_k_ps (sl_k_w (sl_k_w (sl_k_refl hrun) (by simp)) (by simp)))))

theorem sl_trunc128 (w : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 128 w) = w := by bv_decide

/-- After the second `HEX4` (`0x1c20`): the low surrogate `lo`, the code point, the 4-byte store. -/
theorem sl_sur2 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (D : Data) (S : State) (h lo j dst : Nat)
    (hpc : S.pc = base + 0x1c20#64) (hrun : S.status = .Running)
    (h9 : S.readReg64 .x9 = BitVec.ofNat 64 lo) (h12 : S.readReg64 .x12 = c.buf + BitVec.ofNat 64 j)
    (h14 : S.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 dst)
    (hv2 : S.readVReg128 2#5 = ((BitVec.ofNat 32 h) <<< 10).zeroExtend 128)
    (hh : h < 0x400) (hlo : lo < 65536) (hroom : dst + 4 ≤ D.str.length)
    (hfail : ¬ (0xDC00 ≤ lo ∧ lo < 0xE000) → ∀ S' : State, S'.pc = base + Stage2Labels.fail →
      Keeps [.x9, .x10, .x12] S S' → SepWP (machineCode base) target_pc S' (LiveMemory base c entry D) post)
    (hok : 0xDC00 ≤ lo → lo < 0xE000 → ∀ (D' : Data) (S' : State),
      sl_Ext D D' dst (utf8Encode (0x10000 + h * 0x400 + (lo - 0xDC00))) →
      (utf8Encode (0x10000 + h * 0x400 + (lo - 0xDC00))).length = 4 →
      S'.pc = base + 0x1c70#64 → Keeps [.x2, .x3, .x9, .x10, .x12, .x14, .x15] S S' →
      S'.readReg64 .x12 = c.buf + BitVec.ofNat 64 (j + 6) →
      S'.readReg64 .x14 = c.strbuf + BitVec.ofNat 64 (dst + 4) →
      SepWP (machineCode base) target_pc S' (LiveMemory base c entry D') post) :
    SepWP (machineCode base) target_pc S (LiveMemory base c entry D) post := by
  have hf0 := stage2_fetch base stage2_decode_0x1c20
  have hf1 := stage2_fetch base stage2_decode_0x1c24
  have hf2 := stage2_fetch base stage2_decode_0x1c28
  have hf3 := stage2_fetch base stage2_decode_0x1c2c
  have hf4 := stage2_fetch base stage2_decode_0x1c30
  have hcp : BitVec.ofNat 64 lo = (BitVec.ofNat 32 lo).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  have hcpn : (BitVec.ofNat 32 lo).toNat = lo := by simp; omega
  have hhn : (BitVec.ofNat 32 h).toNat = h := by simp; omega
  have h9' : S.readReg64 (Reg.gpr 9#5) = (BitVec.ofNat 32 lo).zeroExtend 64 := by rw [← hcp]; exact h9
  have h12' : S.readReg64 (Reg.gpr 12#5) = c.buf + BitVec.ofNat 64 j := h12
  have h14' : S.readReg64 (Reg.gpr 14#5) = c.strbuf + BitVec.ofNat 64 dst := h14
  clear h9 h12 h14 hcp
  generalize BitVec.ofNat 32 lo = L at hcpn h9'
  generalize BitVec.ofNat 32 h = H at hhn hv2
  subst hcpn hhn
  have e6 : c.buf + BitVec.ofNat 64 j + 6#64 = c.buf + BitVec.ofNat 64 (j + 6) := by
    rw [BitVec.add_assoc, show (6#64) = BitVec.ofNat 64 6 from rfl, ← BitVec.ofNat_add]
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  have hle : (1024#32).ule (L - 56320#32) = decide (¬ (0xDC00 ≤ L.toNat ∧ L.toNat < 0xE000)) := by
    rw [Bool.eq_iff_iff]; simp only [BitVec.ule, decide_eq_true_eq]; constructor
    · intro h1 h2; bv_omega
    · intro h1; bv_omega
  rw [hle]
  by_cases hc : 0xDC00 ≤ L.toNat ∧ L.toNat < 0xE000
  · rw [if_neg (by simp [hc])]
    have hf5 := stage2_fetch base stage2_decode_0x1c34
    have hf6 := stage2_fetch base stage2_decode_0x1c38
    have hf7 := stage2_fetch base stage2_decode_0x1c3c
    have hf8 := stage2_fetch base stage2_decode_0x1c40
    have hf9 := stage2_fetch base stage2_decode_0x1c44
    have hf10 := stage2_fetch base stage2_decode_0x1c48
    have hf11 := stage2_fetch base stage2_decode_0x1c4c
    have hf12 := stage2_fetch base stage2_decode_0x1c50
    have hf13 := stage2_fetch base stage2_decode_0x1c54
    have hf14 := stage2_fetch base stage2_decode_0x1c58
    have hf15 := stage2_fetch base stage2_decode_0x1c5c
    have hf16 := stage2_fetch base stage2_decode_0x1c60
    have hf17 := stage2_fetch base stage2_decode_0x1c64
    have hf18 := stage2_fetch base stage2_decode_0x1c68
    have hf19 := stage2_fetch base stage2_decode_0x1c6c
    clear hle hf0 hf1 hf2 hf3 hf4
    wp_step
    rw [sl_trunc128 (H <<< 10)]
    wp_step
    wp_step
    have hcp := StringEsc.surrogate_cp (H + 0xd800#32) L (by bv_omega) (by bv_omega) hc.1 hc.2
    rw [show H + 0xd800#32 - 0xd800#32 = H by bv_omega] at hcp
    have eH : (H + 0xd800#32).toNat - 0xD800 = H.toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [eH] at hcp
    generalize hC : L - 0xdc00#32 + H <<< 10 + 0x10000#32 = C at hcp
    have hC' : L - 56320#32 + H <<< 10 + 65536#32 = C := hC
    clear hC hC'
    have henc := StringEsc.utf8_4 C (by rw [hcp]; omega) (by rw [hcp]; bv_omega)
    rw [hcp] at henc
    generalize hW : ((C >>> 18 ||| 0xf0#32) ||| ((C >>> 12 &&& 0x3f#32) ||| 0x80#32) <<< 8) |||
        (((C >>> 6 &&& 0x3f#32) ||| 0x80#32) ||| ((C &&& 0x3f#32) ||| 0x80#32) <<< 8) <<< 16 = W at henc
    clear hf5 hf6 hf7
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    refine SepWP.step_str32 (pc := base + 0x1c6c#64)
      (wb := some (Reg.gpr 14#5, c.strbuf + BitVec.ofNat 64 dst + 4#64)) rfl (by simp [hrun]) hf19 rfl
      (by simp only [evalAddrMode]; regs_simp [h14']) ?_ (store32_str base c entry D dst W hroom) rfl ?_
    · rw [Arm64.State.readReg32]; regs_simp []; rw [← hW]; bv_decide
    intro mem
    simp only [applyWriteback, BitVec.add_assoc, BitVec.reduceAdd]
    generalize utf8Encode (0x10000 + H.toNat * 0x400 + (L.toNat - 0xDC00)) = E at henc hok
    have hlen : E.length = 4 := by
      have := congrArg List.length henc; rw [List.length_map, ByteSlice.unpackLE_length] at this; exact this
    refine hok hc.1 hc.2 _ _ (sl_ext_write32 D dst _ W (fun t ht => by
        rw [sl_enc_of_map _ _ henc t ht, sl_unpack_getD 4 W t (by omega)]) (by omega) hroom)
      hlen ?_ ?_ ?_ ?_
    · rfl
    · exact sl_k_mem (sl_k_pc (sl_k_w (by sl_keeps (sl_k_refl hrun)) (by simp)))
    · regs_simp []
    · regs_simp [h14']; rw [show (4#64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  · rw [if_pos (by simp [hc])]
    exact hfail hc _ (by simp [Stage2Labels.fail]) (by sl_keeps (sl_k_refl hrun))

end SimdJson.Stage2
