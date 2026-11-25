import SimdJson.Proofs.StrInline.Ok

/-!
# Stage 2 strings, inline copy: the stores

The last seven instructions of the inline copy (`k + 64 … k + 88`): the tape word, then the
length, the 32 copied bytes and the terminating `0` in the string buffer.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

/-- Lengths of a byte list after `ByteSlice` writes, by `omega` at the bottom. -/
syntax "str_len" : tactic
macro_rules
  | `(tactic| str_len) => `(tactic| first
      | omega
      | (simp (disch := str_len) only [ByteSlice.write64_length, ByteSlice.write32_length,
          ByteSlice.write8_length]; omega))

/-- `regs_simp` that also sees through vector-register writes. -/
local macro "vregs_simp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (config := {decide := true}) only [Arm64.State.readReg64_setPC,
    Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64,
    ProofLib.State.readReg64_writeVReg128, Reg.gpr.injEq, reduceCtorEq, ↓reduceIte, or_false,
    false_or, or_self, $ts,*])

/-- The string buffer after the stores, with the four copied words `a0 … a3`. -/
def storeList (old : List (BitVec 8)) (off len : Nat) (a0 a1 a2 a3 : BitVec 64) :
    List (BitVec 8) :=
  ByteSlice.write8
    (ByteSlice.write64 (ByteSlice.write64 (ByteSlice.write64 (ByteSlice.write64
      (ByteSlice.write32 old off (BitVec.ofNat 32 len))
      (off + 4) a0) (off + 4 + 8) a1) (off + 4 + 16) a2) (off + 4 + 16 + 8) a3)
    (off + 4 + len) 0#8

theorem storeList_eq (old src : List (BitVec 8)) (off len o : Nat) :
    storeList old off len (ByteSlice.readLE src o 8) (ByteSlice.readLE src (o + 8) 8)
      (ByteSlice.readLE src (o + 16) 8) (ByteSlice.readLE src (o + 16 + 8) 8) =
    copyList old src off len o (BitVec.ofNat 32 len) := rfl

theorem inline_store_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State) (k : BitVec 64)
    (tsz off len : Nat) (a0 a1 a2 a3 : BitVec 64)
    (hpc : s.pc = base + (k + 64#64)) (hrun : s.status = .Running)
    (hf9 : (machineCode base).fetch (base + (k + 64#64)) =
      some (.addSubShift .W64 .SUB (.gpr 14#5) (.gpr 5#5) (.gpr 28#5) .LSL 0))
    (hf10 : (machineCode base).fetch (base + (k + 68#64)) =
      some (.logicalShift .W64 .ORR (.gpr 14#5) (.gpr 14#5) (.gpr 19#5) .LSL 0))
    (hf11 : (machineCode base).fetch (base + (k + 72#64)) =
      some (.str .X64 (.gpr 14#5) (.PostIndex (.gpr 4#5) 8#64)))
    (hf12 : (machineCode base).fetch (base + (k + 76#64)) =
      some (.str .W32 (.gpr 12#5) (.PostIndex (.gpr 5#5) 4#64)))
    (hf13 : (machineCode base).fetch (base + (k + 80#64)) =
      some (.stpSimd .Q128 0#5 1#5 (.Offset (.gpr 5#5) 0#64)))
    (hf14 : (machineCode base).fetch (base + (k + 84#64)) =
      some (.str .B8 .xzr (.RegOffset (.gpr 5#5) (.gpr 12#5) .UXTX 0)))
    (hf15 : (machineCode base).fetch (base + (k + 88#64)) =
      some (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 5#5) (.gpr 15#5) .LSL 0))
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * tsz)) (htm : tsz < c.tapeCap)
    (hx5 : s.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 off) (hx28 : s.readReg64 .x28 = c.strbuf)
    (hx19 : s.readReg64 .x19 = 0x2200000000000000#64)
    (hx12 : s.readReg64 .x12 = BitVec.ofNat 64 len)
    (hx15 : s.readReg64 .x15 = BitVec.ofNat 64 (len + 1))
    (hv0 : (s.readVReg128 0#5).extractLsb' 0 64 = a0)
    (hv1 : (s.readVReg128 0#5).extractLsb' 64 64 = a1)
    (hv2 : (s.readVReg128 1#5).extractLsb' 0 64 = a2)
    (hv3 : (s.readVReg128 1#5).extractLsb' 64 64 = a3)
    (hlen : len ≤ 32) (hroom : off + 37 ≤ d.str.length) (hoff : off < 2 ^ 56) :
    (hnext : ∀ s' : State, s'.pc = base + (k + 92#64) → s'.status = .Running → s'.sp = s.sp →
      (∀ r : Reg, r ∉ [Reg.x4, .x5, .x14] → s'.readReg64 r = s.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) →
      s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (tsz + 1)) →
      s'.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 (off + (4 + len + 1)) →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry { d with
        tape := u64Set d.tape tsz (Tape.word Tape.tagString off).toBitVec,
        str := storeList d.str off len a0 a1 a2 a3 }) post) →
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  intro hnext
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine step_str64_post8 (by simp) (by simp [hrun]) hf11 (by vregs_simp [hx4])
    (by vregs_simp [] <;> rfl) (live_tape_store64 base c entry d tsz htm _) rfl ?_
  intro m1
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [string_word _ _ hoff]
  refine step_str32_post4 (v := BitVec.ofNat 32 len) (by simp) (by simp [hrun]) hf12
    (by vregs_simp [hx5]) ?_ (live_str_store32 base c entry _ off _ _ (by simp only []; omega) rfl)
    rfl ?_
  · simp only [Arm64.State.readReg32]
    vregs_simp [hx12]
    apply BitVec.eq_of_toNat_eq; simp <;> omega
  intro m2
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine step_stpq (a := c.strbuf + (BitVec.ofNat 64 off + 4#64)) (by simp) (by simp [hrun]) hf13
    (by vregs_simp [hx5])
    (live_str_store64 base c entry _ (off + 4) _ _ (by simp only []; str_len) (by bv_omega))
    (live_str_store64 base c entry _ (off + 4 + 8) _ _ (by simp only []; str_len) (by bv_omega))
    (live_str_store64 base c entry _ (off + 4 + 16) _ _ (by simp only []; str_len) (by bv_omega))
    (live_str_store64 base c entry _ (off + 4 + 16 + 8) _ _ (by simp only []; str_len)
      (by bv_omega)) rfl ?_
  intro m3
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine step_strb_zr_reg (a := c.strbuf + (BitVec.ofNat 64 off + 4#64))
    (b := BitVec.ofNat 64 len) (by simp) (by simp [hrun]) hf14 (by vregs_simp [hx5])
    (by vregs_simp [hx12])
    (live_str_store8 base c entry _ (off + 4 + len) _ _ (by simp only []; str_len) (by bv_omega))
    rfl ?_
  intro m4
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_step
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [ProofLib.State.readVReg128_setPC, ProofLib.State.readVReg128_setMem,
    ProofLib.State.readVReg128_writeReg64, hv0, hv1, hv2, hv3]
  refine hnext _ (by simp) (by simp [hrun]) (by simp) ?_ (fun i => by simp) (by vregs_simp [hx4]; bv_omega)
    (by vregs_simp [hx5, hx15]; bv_omega)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain ⟨h4, h5, h14⟩ := hr
  simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setMem,
    Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h4,
    Arm64.State.readReg64_writeReg64_ne _ _ _ _ h5, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h14]

end SimdJson.Stage2
