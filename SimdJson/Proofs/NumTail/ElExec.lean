import SimdJson.Proofs.NumTail.Table
import SimdJson.Proofs.NumTail.ElArith

/-!
# Number tails: `EISEL_LEMIRE_Q48` at any site

`el_inline_spec`: the 30 instructions of the macro `EISEL_LEMIRE_Q48 slow, zero` at the code
offset `k` compute `elInline`: they branch to `zero` on `sig = 0`, to `slow` when `elInline`
defers, and otherwise store `'d' << 56` and the double's bits (sign included) to the tape.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (elInline clz64 signBit)
open SimdJson.Format.Stage2Tables (fastPow5)
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)

set_option linter.literalFetch false

/-- Normalise `base + (k + a) + b` program counters. -/
local macro "nsimp" : tactic => `(tactic| simp only [BitVec.add_assoc, BitVec.reduceAdd])

/-- What a stretch of code that writes only the general registers `ws` and the vector registers
    `vs` leaves unchanged. -/
def KeepsVT (ws : List Reg) (vs : List (BitVec 5)) (s s' : State) : Prop :=
  s'.status = .Running ∧ s'.sp = s.sp ∧
  (∀ r : Reg, r ∉ ws → s'.readReg64 r = s.readReg64 r) ∧
  (∀ i : BitVec 5, i ∉ vs → s'.readVReg128 i = s.readVReg128 i)

theorem el_inline_spec {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (k o0 o1 o2 o3 slow zero : BitVec 64) (sig : Nat) (e : Int) (neg : Bool) (m : Nat)
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hf0 : (machineCode base).fetch (base + k) = some (.cbz .W64 false (.gpr 14#5) o0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 13#5) 48#12 false))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) =
      some (.addSubImm .W64 .SUBS .xzr (.gpr 10#5) 95#12 false))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) = some (.bCond .HI o1))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 27#5) (.gpr 13#5) .LSL 4))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.ldp .W64 false (.gpr 15#5) (.gpr 12#5) (.Offset (.gpr 12#5) 0#64)))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) =
      some (.dataProc1 .W64 .CLZ (.gpr 10#5) (.gpr 14#5)))
    (hf7 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.addSubShift .W64 .SUB (.gpr 12#5) (.gpr 12#5) (.gpr 10#5) .LSL 0))
    (hf8 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.fmovGprVec true 1#2 0#2 7#3 12#5 0#5))
    (hf9 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.dataProc2 .W64 .LSLV (.gpr 10#5) (.gpr 14#5) (.gpr 10#5)))
    (hf10 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.dataProc3 .W64 .MADD (.gpr 12#5) (.gpr 10#5) (.gpr 15#5) .xzr))
    (hf11 : (machineCode base).fetch (base + (k + 44#64)) =
      some (.dataProc3 .W64 .UMULH (.gpr 15#5) (.gpr 10#5) (.gpr 15#5) .xzr))
    (hf12 : (machineCode base).fetch (base + (k + 48#64)) =
      some (.logicalImm .W64 .AND (.gpr 10#5) (.gpr 15#5) 511#64))
    (hf13 : (machineCode base).fetch (base + (k + 52#64)) =
      some (.addSubImm .W64 .SUBS .xzr (.gpr 10#5) 511#12 false))
    (hf14 : (machineCode base).fetch (base + (k + 56#64)) = some (.bCond .EQ o2))
    (hf15 : (machineCode base).fetch (base + (k + 60#64)) =
      some (.bitfield .W64 .UBFM (.gpr 10#5) (.gpr 15#5) 63 63))
    (hf16 : (machineCode base).fetch (base + (k + 64#64)) =
      some (.dataProc2 .W64 .LSRV (.gpr 15#5) (.gpr 15#5) (.gpr 10#5)))
    (hf17 : (machineCode base).fetch (base + (k + 68#64)) =
      some (.addSubImm .W64 .SUBS .xzr (.gpr 12#5) 1#12 false))
    (hf18 : (machineCode base).fetch (base + (k + 72#64)) =
      some (.logicalImm .W64 .AND (.gpr 12#5) (.gpr 15#5) 1023#64))
    (hf19 : (machineCode base).fetch (base + (k + 76#64)) =
      some (.logicalImm .W64 .EOR (.gpr 12#5) (.gpr 12#5) 512#64))
    (hf20 : (machineCode base).fetch (base + (k + 80#64)) =
      some (.condCompareImm .W64 true (.gpr 12#5) 0#5 0#4 .LS))
    (hf21 : (machineCode base).fetch (base + (k + 84#64)) = some (.bCond .EQ o3))
    (hf22 : (machineCode base).fetch (base + (k + 88#64)) =
      some (.fmovGprVec true 1#2 0#2 6#3 0#5 12#5))
    (hf23 : (machineCode base).fetch (base + (k + 92#64)) =
      some (.addSubImm .W64 .ADD (.gpr 14#5) (.gpr 15#5) 512#12 false))
    (hf24 : (machineCode base).fetch (base + (k + 96#64)) =
      some (.bitfield .W64 .UBFM (.gpr 14#5) (.gpr 14#5) 10 63))
    (hf25 : (machineCode base).fetch (base + (k + 100#64)) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 10#5) .LSL 0))
    (hf26 : (machineCode base).fetch (base + (k + 104#64)) =
      some (.addSubShift .W64 .ADD (.gpr 12#5) (.gpr 12#5) (.gpr 14#5) .LSR 53))
    (hf27 : (machineCode base).fetch (base + (k + 108#64)) =
      some (.bitfield .W64 .BFM (.gpr 14#5) (.gpr 12#5) 12 10))
    (hf28 : (machineCode base).fetch (base + (k + 112#64)) =
      some (.logicalShift .W64 .ORR (.gpr 14#5) (.gpr 14#5) (.gpr 11#5) .LSL 63))
    (hf29 : (machineCode base).fetch (base + (k + 116#64)) =
      some (.stp .W64 (.gpr 26#5) (.gpr 14#5) (.PostIndex (.gpr 4#5) 16#64)))
    (hzero_t : base + k + o0 = zero) (hslow1 : base + (k + 12#64) + o1 = slow)
    (hslow2 : base + (k + 56#64) + o2 = slow) (hslow3 : base + (k + 84#64) + o3 = slow)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = if neg then 1#64 else 0#64)
    (hx27 : s.readReg64 .x27 = c.tables + 1952#64)
    (hx26 : s.readReg64 .x26 = 0x6400000000000000#64)
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * m)) (hm : m + 1 < c.tapeCap)
    (hzero : sig = 0 → ∀ s' : State, s'.pc = zero → KeepsVT [] [] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hslow : 0 < sig → elInline sig e = none → ∀ s' : State, s'.pc = slow →
      KeepsVT [.x10, .x12, .x15] [0#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hdone : 0 < sig → ∀ bits : Nat, elInline sig e = some bits → ∀ s' : State,
      s'.pc = base + (k + 120#64) → KeepsVT [.x4, .x10, .x12, .x14, .x15] [0#5] s s' →
      s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (m + 2)) →
      SepWP (machineCode base) target_pc s'
        (LiveMemory base c entry { d with tape := (u64Set (u64Set d.tape m 0x6400000000000000#64)
          (m + 1) (BitVec.ofNat 64 (signBit neg + bits))) }) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  wp_step
  by_cases hz : sig = 0
  · subst hz
    rw [if_pos (by decide)]
    exact hzero rfl _ (by simp) ⟨by simp [hrun], by simp, fun r _ => by simp, fun i _ => by simp⟩
  have h0 : 0 < sig := by omega
  have hsig0 : ¬ (BitVec.ofNat 64 sig == 0#64) = true := by
    rw [beq_iff_eq]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
  rw [if_neg hsig0]
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  by_cases hr : (95#64).ult (BitVec.ofInt 64 e + 48#64) = true
  · rw [if_pos hr]
    refine hslow h0 (by unfold elInline; rw [if_pos ((el_range_iff e he1 he2).1 hr)]) _ (by simp)
      ⟨by simp [hrun], by simp, ?_, fun i _ => by simp⟩
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨a10, a12, a15⟩ := hr'
    simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10]
  rw [if_neg hr]
  have hre : -48 ≤ e ∧ e ≤ 47 := by
    have h := mt (el_range_iff e he1 he2).2 hr; omega
  nsimp; wp_step; nsimp
  refine nt_step_ldp64_off0 (by simp) (by simp [hrun]) hf5
    (by regs_simp [hx27]; rw [BitVec.add_assoc])
    (load_fastPow5_t base c entry d e hre.1 hre.2) (load_fastPow5_be base c entry d e hre.1 hre.2)
    rfl ?_
  nsimp
  generalize hX : BitVec.ofNat 64 sig = X at *
  generalize hT : BitVec.ofNat 64 (fastPow5 e).1 = T at *
  generalize hB : BitVec.ofNat 64 (fastPow5 e).2 = B at *
  wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp
  generalize hI : X <<< (X.clz.toNat % 64) = I at *
  generalize hH : BitVec.truncate 64 ((BitVec.zeroExtend 128 I * BitVec.zeroExtend 128 T) >>> 64) = H at *
  generalize hL : I * T = L at *
  obtain ⟨r1, r2, r3⟩ := el_inline_regs sig e h0 hsig hre.1 hre.2 X T B I H L _ hX hT hB hI hH hL rfl
  wp_step; nsimp; wp_step; nsimp; wp_step
  by_cases hc1 : (H &&& 511#64 == 511#64) = true
  · rw [if_pos hc1]
    refine hslow h0 (r1 hc1) _ (by simp) ⟨by simp [hrun], by simp, ?_, fun i hi => ?_⟩
    · intro r hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      obtain ⟨a10, a12, a15⟩ := hr'
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15, State.readReg64_writeVReg128]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      simp [hi]
  rw [if_neg hc1]
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  nsimp; wp_step
  generalize hH2 : H >>> ((H >>> 63).toNat % 64) = H2 at *
  by_cases hc2 : (if L.ule 1#64 = true then H2 &&& 1023#64 ^^^ 512#64 == 0#64 else false) = true
  · rw [if_pos hc2]
    refine hslow h0 (r2 hc1 hc2) _ (by simp) ⟨by simp [hrun], by simp, ?_, fun i hi => ?_⟩
    · intro r hr'
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
      obtain ⟨a10, a12, a15⟩ := hr'
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
        Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15, State.readReg64_writeVReg128]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      simp [hi]
  rw [if_neg hc2]
  obtain ⟨bits, hbits, hpack⟩ := r3 hc1 hc2
  nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step; nsimp; wp_step
  nsimp; wp_step; nsimp
  rw [hpack neg, live_tape2_split base c entry d m (m + 1) (by omega) hm]
  have ha1 : c.tape + BitVec.ofNat 64 (8 * (m + 1)) = c.tape + BitVec.ofNat 64 (8 * m) + 8#64 := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  refine nt_step_stp64_post (v1 := 0x6400000000000000#64)
    (v2 := BitVec.ofNat 64 (signBit neg + bits)) (by simp) (by simp [hrun]) hf29
    (by regs_simp [hx4, ProofLib.State.readReg64_writeVReg128])
    (by regs_simp [hx26, ProofLib.State.readReg64_writeVReg128]) (by regs_simp []) (SepStore64.left (SepStore64.here rfl))
    (SepStore64.right (SepStore64.left (SepStore64.here ha1))) rfl ?_
  intro mem
  rw [live_tape2_join base c entry d m (m + 1) (by omega) hm]
  refine hdone h0 bits hbits _ (by simp) ⟨by simp [hrun], by simp, ?_, fun i hi => ?_⟩ ?_
  · intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr'
    obtain ⟨a4, a10, a12, a14, a15⟩ := hr'
    simp only [Arm64.State.readReg64_setMem, Arm64.State.readReg64_setPC,
      Arm64.State.readReg64_setPState, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a4,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a10, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a12,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ a14, Arm64.State.readReg64_writeReg64_ne _ _ _ _ a15,
      State.readReg64_writeVReg128]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    simp [hi]
  · regs_simp [hx4, ProofLib.State.readReg64_writeVReg128]
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

end SimdJson.Stage2
