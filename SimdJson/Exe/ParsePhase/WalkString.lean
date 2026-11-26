import SimdJson.Exe.ParsePhase.WalkInv

/-!
# Parse phase: `.Lexe_used`, one string word

From `.Lexe_walk` with `x10` below `x11` and a word tagged `"` at `x10`: load its length from the
string buffer and take the larger of `x27` and the string's end (`.Lexe_walk_string`), back to
`.Lexe_walk` one word on.
-/

namespace SimdJson.Exe.ParsePhase

open Arm64 ProofLib SimdJson.Generated

set_option linter.literalFetch false

local macro "regs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false, false_or, or_self, $ts,*])

theorem pp_csel_max (acc off len : Nat) (W : BitVec 64) (hW : W.toNat = off)
    (hb : off + 4 + len + 1 < 2 ^ 64) (hacc : acc < 2 ^ 64) :
    (if (BitVec.ofNat 64 acc).ult (W + BitVec.ofNat 64 len + 5#64) = true then
      W + BitVec.ofNat 64 len + 5#64 else BitVec.ofNat 64 acc) =
      BitVec.ofNat 64 (max acc (off + 4 + len + 1)) := by
  have hX : (W + BitVec.ofNat 64 len + 5#64).toNat = off + 4 + len + 1 := by
    have h5 : (5#64 : BitVec 64).toNat = 5 := rfl
    rw [BitVec.toNat_add, BitVec.toNat_add, hW, BitVec.toNat_ofNat, h5]
    omega
  have hA : (BitVec.ofNat 64 acc).toNat = acc := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc]
  split
  · rename_i h
    rw [BitVec.ult, hA, hX] at h
    apply BitVec.eq_of_toNat_eq
    rw [hX, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp at h; omega
  · rename_i h
    rw [BitVec.ult, hA, hX] at h
    simp at h
    rw [Nat.max_eq_left (by omega)]

/-- **A string word.** -/
theorem pp_walk_string {post : State → SepProp → Prop} {oom : State → SepProp} {tgt : BitVec 64}
    (s0 u : State) (P : SepProp) (tape strb w : BitVec 64) (v : BitVec 32) (n i acc len : Nat)
    (hu : WalkAt s0 tape n i acc u)
    (hlt : (tape + BitVec.ofNat 64 (8 * (n - 1))).ule (tape + BitVec.ofNat 64 (8 * i)) = false)
    (hl : SepLoad64 (tape + BitVec.ofNat 64 (8 * i)) P w)
    (hs : w >>> 56 = 34#64)
    (h26 : s0.readReg64 .x26 = strb)
    (hl2 : SepLoad32 (strb + (w &&& 0xffffffffffffff#64)) P v)
    (hv : v.zeroExtend 64 = BitVec.ofNat 64 len)
    (hb : (w &&& 0xffffffffffffff#64).toNat + 4 + len + 1 < 2 ^ 64) (hacc : acc < 2 ^ 64)
    (hnext : ∀ u', WalkAt s0 tape n (i + 1)
        (max acc ((w &&& 0xffffffffffffff#64).toNat + 4 + len + 1)) u' →
      SepWP exeProgram tgt u' P post oom) :
    SepWP exeProgram tgt u P post oom := by
  have hf0 := pp_fetch_tail (pc := 0x403ca8#64) ppt_decode_0x18
  have hf1 := pp_fetch_tail (pc := 0x403cac#64) ppt_decode_0x1c
  have hf2 := pp_fetch_tail (pc := 0x403cb0#64) ppt_decode_0x20
  have hf3 := pp_fetch_tail (pc := 0x403cb4#64) ppt_decode_0x24
  have hf4 := pp_fetch_tail (pc := 0x403cb8#64) ppt_decode_0x28
  have hf5 := pp_fetch_tail (pc := 0x403cbc#64) ppt_decode_0x2c
  have hg0 := pp_fetch_tail (pc := 0x403cd8#64) ppt_decode_0x48
  have hg1 := pp_fetch_tail (pc := 0x403cdc#64) ppt_decode_0x4c
  have hg2 := pp_fetch_tail (pc := 0x403ce0#64) ppt_decode_0x50
  have hg3 := pp_fetch_tail (pc := 0x403ce4#64) ppt_decode_0x54
  have hg4 := pp_fetch_tail (pc := 0x403ce8#64) ppt_decode_0x58
  have hg5 := pp_fetch_tail (pc := 0x403cec#64) ppt_decode_0x5c
  have hg6 := pp_fetch_tail (pc := 0x403cf0#64) ppt_decode_0x60
  have hpc := hu.pc
  have hrun := hu.run
  have h10 := hu.x10
  have h11 := hu.x11
  have h14 := hu.x14
  have h15 := hu.x15
  have h27 := hu.x27
  have h26' : u.readReg64 .x26 = strb := by rw [hu.regs _ (by simp [walkClobbers]), h26]
  have ha : tape + BitVec.ofNat 64 (8 * i) + 8#64 = tape + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [BitVec.add_assoc, pp_ofNat_8_succ]
  have hx27 := pp_csel_max acc _ len _ rfl hb hacc
  generalize (w &&& 0xffffffffffffff#64).toNat + 4 + len + 1 = E at *
  generalize hB : tape + BitVec.ofNat 64 (8 * (n - 1)) = b at *
  generalize tape + BitVec.ofNat 64 (8 * i) = a at *
  generalize exeProgram = prog at *
  sym_block 2
  refine pp_step_ldr_x12_post (by simp) (by simp [hrun]) hf2 (by simp [h10]) hl ?_
  sym_block (hints := "t") 4
  refine pp_step_ldr_w13_reg (by simp) (by simp [hrun]) hg1 (by simp [h26']) (by simp) hl2 ?_
  sym_block 5
  rw [hv] at *
  refine hnext _ ⟨by simp, by simp [hrun], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · regs_simp [ha]
  · regs_simp [h11]; exact hB.symm
  · regs_simp [h14]
  · regs_simp [h15]
  · regs_simp [h27, hx27]
  · simp [hu.trace]
  · simp [hu.sp]
  · intro r hr
    obtain ⟨n10, n11, n12, n13, n14, n15, n27⟩ := pp_not_clobber hr
    simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ n10,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ n12, Arm64.State.readReg64_writeReg64_ne _ _ _ _ n13,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ n27]
    exact hu.regs r hr

end SimdJson.Exe.ParsePhase
