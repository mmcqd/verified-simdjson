import SimdJson.Proofs.Big.Decodes

/-!
# Big-integer routines: definitions and shared lemmas

The exact float fallback keeps 44-word (2,816-bit) little-endian integers in its stack frame.

* `bigValN f n`: the value of the first `n` words of `f`; `bigVal f = bigValN f 44`;
* `bigBuf_load` / `bigBuf_store`: one word of a `u64Buf` as a load / store witness;
* `Keeps.*`: closure of `Keeps` under the state updates of straight-line code;
* step wrappers for the addressing modes the routines use.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Buf u64Buf_focus u64Buf_unfocus u64BufRest u64Set u64Buf_congr)

set_option linter.literalFetch false

/-! ## The value of a buffer -/

/-- The value of the first `n` words of `f`, least significant first. -/
def bigValN (f : Nat → BitVec 64) : Nat → Nat
  | 0 => 0
  | n + 1 => bigValN f n + (f n).toNat * 2 ^ (64 * n)

/-- The value of a 44-word big integer: `Σ_{i<44} (f i).toNat · 2^(64 i)`. -/
def bigVal (f : Nat → BitVec 64) : Nat := bigValN f 44

theorem bigValN_zero (f : Nat → BitVec 64) : bigValN f 0 = 0 := rfl

theorem bigValN_succ (f : Nat → BitVec 64) (n : Nat) :
    bigValN f (n + 1) = bigValN f n + (f n).toNat * 2 ^ (64 * n) := rfl

theorem bigValN_congr {f g : Nat → BitVec 64} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    bigValN f n = bigValN g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bigValN_succ, bigValN_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem bigValN_lt (f : Nat → BitVec 64) (n : Nat) : bigValN f n < 2 ^ (64 * n) := by
  induction n with
  | zero => simp [bigValN]
  | succ n ih =>
    rw [bigValN_succ]
    have hf : (f n).toNat < 2 ^ 64 := (f n).isLt
    generalize (f n).toNat = x at *
    generalize bigValN f n = v at *
    have e : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [e]
    generalize 2 ^ (64 * n) = P at *
    generalize 2 ^ 64 = Q at *
    have : x * P + P ≤ P * Q := by
      rw [Nat.mul_comm P Q, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hf
    omega

theorem bigVal_lt (f : Nat → BitVec 64) : bigVal f < 2 ^ 2816 := bigValN_lt f 44

/-- Splitting off the top part: the first `n + k` words are the first `n` and `2^(64 n)` times
    the `k` words from `n` on. -/
theorem bigValN_add (f : Nat → BitVec 64) (n k : Nat) :
    bigValN f (n + k) = bigValN f n + 2 ^ (64 * n) * bigValN (fun i => f (n + i)) k := by
  induction k with
  | zero => simp [bigValN]
  | succ k ih =>
    rw [← Nat.add_assoc, bigValN_succ, ih, bigValN_succ, Nat.mul_add, Nat.add_assoc]
    congr 2
    rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm (f (n + k)).toNat, Nat.mul_assoc]
    rw [Nat.mul_comm (2 ^ (64 * k))]

/-- Splitting off the bottom word. -/
theorem bigValN_succ_low (f : Nat → BitVec 64) (n : Nat) :
    bigValN f (n + 1) = (f 0).toNat + 2 ^ 64 * bigValN (fun i => f (i + 1)) n := by
  rw [Nat.add_comm n 1, bigValN_add]
  simp only [bigValN, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
  congr 2
  apply bigValN_congr; intro i _; rw [Nat.add_comm]

theorem bigValN_eq_zero {f : Nat → BitVec 64} {n : Nat} (h : ∀ i, i < n → f i = 0#64) :
    bigValN f n = 0 := by
  rw [bigValN_congr (g := fun _ => 0#64) h]
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [bigValN_succ, ih]; simp

/-- Words at or above `n` with zero do not contribute. -/
theorem bigValN_top_zero {f : Nat → BitVec 64} {n m : Nat} (hnm : n ≤ m)
    (h : ∀ i, n ≤ i → i < m → f i = 0#64) : bigValN f m = bigValN f n := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  rw [bigValN_add, bigValN_eq_zero (fun i hi => h (n + i) (by omega) (by omega))]
  simp

/-! ## Carries -/

/-- The carry chain of `AddWithCarry64`: `x + y + cin = res + 2^64 · cout`. -/
theorem awc_nat (x y : BitVec 64) (c : Bool) :
    x.toNat + y.toNat + (if c then 1 else 0) =
      (AddWithCarry64 x y c).1.toNat + 2 ^ 64 * (if (AddWithCarry64 x y c).2.c then 1 else 0) := by
  simp only [AddWithCarry64]
  have hx := x.isLt
  have hy := y.isLt
  have hU : ((if c = true then 1#65 else 0#65) + (BitVec.zeroExtend 65 y + BitVec.zeroExtend 65 x)).toNat
      = x.toNat + y.toNat + (if c = true then 1 else 0) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega)]
    cases c
    · rw [if_neg (by decide), if_neg (by decide), BitVec.toNat_ofNat]; omega
    · rw [if_pos rfl, if_pos rfl, BitVec.toNat_ofNat]; omega
  simp only [BitVec.msb_eq_decide, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, hU]
  have hk : (if c = true then 1 else 0) ≤ 1 := by split <;> omega
  generalize (if c = true then 1 else 0) = k at *
  generalize x.toNat = X at *
  generalize y.toNat = Y at *
  by_cases h : 2 ^ (65 - 1) ≤ X + Y + k
  · simp only [decide_eq_true h, if_pos]; omega
  · simp only [decide_eq_false h]; simp only [Bool.false_eq_true, if_false]; omega

/-- The borrow out of a subtraction step, from the carry flag. -/
def borrowOf (c : Bool) : Nat := if c then 0 else 1

/-- One `sbcs` step: `x + 2^64 · borrow_out = (x - y - borrow_in) + y + borrow_in`. -/
theorem sbc_nat (x y : BitVec 64) (c : Bool) :
    x.toNat + 2 ^ 64 * borrowOf (AddWithCarry64 x (~~~y) c).2.c =
      (x - y - (if c = true then 0#64 else 1#64)).toNat + y.toNat + borrowOf c := by
  have h := awc_nat x (~~~y) c
  have hr : (AddWithCarry64 x (~~~y) c).1.toNat = (x - y - (if c = true then 0#64 else 1#64)).toNat := by
    have hl := (AddWithCarry64 x (~~~y) c).1.isLt
    have hx := x.isLt
    have hy := y.isLt
    rw [BitVec.toNat_not] at h
    generalize (AddWithCarry64 x (~~~y) c).2.c = c' at *
    generalize (AddWithCarry64 x (~~~y) c).1.toNat = r at *
    cases c <;> cases c' <;> simp only [BitVec.toNat_sub, Bool.false_eq_true, if_false, if_true,
      BitVec.toNat_ofNat] at h ⊢ <;> omega
  rw [← hr]
  have hx := x.isLt
  have hy := y.isLt
  rw [BitVec.toNat_not] at h
  generalize (AddWithCarry64 x (~~~y) c).2.c = c' at *
  generalize (AddWithCarry64 x (~~~y) c).1.toNat = r at *
  cases c <;> cases c' <;> simp only [borrowOf, Bool.false_eq_true, if_false, if_true] at h ⊢ <;> omega

/-! ## One word of a buffer -/

theorem bigBuf_load {a addr : BitVec 64} {n i : Nat} {f : Nat → BitVec 64} {R : SepProp}
    (hi : i < n) (haddr : a + BitVec.ofNat 64 (8 * i) = addr) :
    SepLoad64 addr (u64Buf a n f ∗ R) (f i) :=
  SepLoad64.left (SepLoad64.of_eq_addr (u64Buf_focus a n i f hi) haddr)

theorem bigBuf_store {a addr v : BitVec 64} {n i : Nat} {f : Nat → BitVec 64} {R : SepProp}
    (hi : i < n) (haddr : a + BitVec.ofNat 64 (8 * i) = addr) :
    SepStore64 addr v (u64Buf a n f ∗ R) (u64Buf a n (u64Set f i v) ∗ R) :=
  SepStore64.left (SepStore64.of_eq_addr (u64Buf_focus a n i f hi)
    (u64Buf_unfocus a n i f v hi).symm haddr)

theorem bigBuf_load_eq {a addr v : BitVec 64} {n i : Nat} {f : Nat → BitVec 64} {R : SepProp}
    (hi : i < n) (haddr : a + BitVec.ofNat 64 (8 * i) = addr) (hv : f i = v) :
    SepLoad64 addr (u64Buf a n f ∗ R) v := hv ▸ bigBuf_load hi haddr

/-- A load from the second of two buffers. -/
theorem bigBuf_load2 {a addr : BitVec 64} {n i : Nat} {f : Nat → BitVec 64} {L R : SepProp}
    (hi : i < n) (haddr : a + BitVec.ofNat 64 (8 * i) = addr) :
    SepLoad64 addr (L ∗ u64Buf a n f ∗ R) (f i) :=
  SepLoad64.right (bigBuf_load hi haddr)

theorem u64Set_apply (f : Nat → BitVec 64) (i j : Nat) (v : BitVec 64) :
    u64Set f i v j = if j = i then v else f j := rfl

/-! ## `Keeps` along straight-line code -/

theorem Keeps.refl (ws : List Reg) (s : State) (hrun : s.status = .Running) : Keeps ws s s :=
  ⟨hrun, rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem Keeps.trans {ws : List Reg} {s1 s2 s3 : State} (h1 : Keeps ws s1 s2)
    (h2 : Keeps ws s2 s3) : Keeps ws s1 s3 :=
  ⟨h2.1, h2.2.1.trans h1.2.1, fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
    fun i => (h2.2.2.2 i).trans (h1.2.2.2 i)⟩

theorem Keeps.mono {ws ws' : List Reg} {s s' : State} (h : Keeps ws s s')
    (hsub : ∀ r, r ∈ ws → r ∈ ws') : Keeps ws' s s' :=
  ⟨h.1, h.2.1, fun r hr => h.2.2.1 r (fun hm => hr (hsub r hm)), h.2.2.2⟩

theorem Keeps.setPC {ws : List Reg} {s0 s : State} {pc : BitVec 64} (h : Keeps ws s0 s) :
    Keeps ws s0 (s.setPC pc) :=
  ⟨by simpa using h.1, by simpa using h.2.1,
    fun r hr => by rw [Arm64.State.readReg64_setPC]; exact h.2.2.1 r hr,
    fun i => by simpa using h.2.2.2 i⟩

theorem Keeps.setMem {ws : List Reg} {s0 s : State} {m : Memory} (h : Keeps ws s0 s) :
    Keeps ws s0 (s.setMem m) :=
  ⟨by simpa using h.1, by simpa using h.2.1,
    fun r hr => by rw [Arm64.State.readReg64_setMem]; exact h.2.2.1 r hr,
    fun i => by simpa using h.2.2.2 i⟩

theorem Keeps.setPState {ws : List Reg} {s0 s : State} {p : PState} (h : Keeps ws s0 s) :
    Keeps ws s0 (s.setPState p) :=
  ⟨by simpa using h.1, by simpa using h.2.1,
    fun r hr => by rw [Arm64.State.readReg64_setPState]; exact h.2.2.1 r hr,
    fun i => by simpa using h.2.2.2 i⟩

theorem Keeps.write {ws : List Reg} {s0 s : State} {r : Reg} {v : BitVec 64} (h : Keeps ws s0 s)
    (hm : r ∈ ws) (hsp : r ≠ .sp) : Keeps ws s0 (s.writeReg64 r v) := by
  refine ⟨?_, ?_, fun r' hr' => ?_, fun i => by simpa using h.2.2.2 i⟩
  · have := h.1; cases s; simpa [State.writeReg64] using this
  · have := h.2.1; cases s; cases r <;> simp_all [State.writeReg64]
  · have hne : r' ≠ r := fun e => hr' (e ▸ hm)
    rw [Arm64.State.readReg64_writeReg64_ne _ _ _ _ hne]; exact h.2.2.1 r' hr'

theorem Keeps.write_xzr {ws : List Reg} {s0 s : State} {v : BitVec 64} (h : Keeps ws s0 s) :
    Keeps ws s0 (s.writeReg64 .xzr v) := by
  have e : s.writeReg64 .xzr v = s := by cases s; rfl
  rw [e]; exact h

/-- Close a `Keeps ws s0 (… s …)` goal for a chain of `writeReg64` / `setPC` / `setMem` /
    `setPState` over `s`, from `h : Keeps ws s0 s`. -/
syntax "keeps_step" : tactic
macro_rules | `(tactic| keeps_step) => `(tactic| with_reducible refine Keeps.setMem ?_)
macro_rules | `(tactic| keeps_step) => `(tactic| with_reducible refine Keeps.setPC ?_)
macro_rules | `(tactic| keeps_step) => `(tactic| with_reducible refine Keeps.setPState ?_)
macro_rules | `(tactic| keeps_step) => `(tactic| with_reducible refine Keeps.write_xzr ?_)
macro_rules
  | `(tactic| keeps_step) => `(tactic| with_reducible refine Keeps.write ?_ (by simp) (by simp))

macro "keeps_tac " h:term : tactic => `(tactic| ((repeat keeps_step); exact $h))

theorem addr_step (a : BitVec 64) (c j : Nat) :
    a + BitVec.ofNat 64 (c * j) + BitVec.ofNat 64 c = a + BitVec.ofNat 64 (c * (j + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem lsl3_eq (i : Nat) (hi : i < 2 ^ 61) :
    BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  rw [show i * 2 ^ 3 = 8 * i by omega]

theorem one_sle_ofNat {i : Nat} (hi : i < 2 ^ 63) :
    ((1#64).sle (BitVec.ofNat 64 i) = true) ↔ 1 ≤ i := by
  simp only [BitVec.sle, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond]; simp; omega

theorem ofNat_sub_one {i : Nat} (hi : 1 ≤ i) : BitVec.ofNat 64 i - 1#64 = BitVec.ofNat 64 (i - 1) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem ofNat_succ_sub_one (n : Nat) : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem ofNat_succ_ne_one {n : Nat} (hn : n + 1 < 2 ^ 64) :
    ((BitVec.ofNat 64 (n + 1) != 1#64) = true) ↔ n ≠ 0 := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro h h0; subst h0; exact h rfl
  · intro h h1
    have := congrArg BitVec.toNat h1
    simp at this; omega

/-! ## Step wrappers -/

/-- `ldr xt, [xn, #imm]`. -/
theorem big_step_ldr64_off {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W64 .X64 false (.gpr rt) (.Offset (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad64 (a + imm) P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rt) v).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr64 (ea := a + imm) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `ldr xt, [xn], #imm`. -/
theorem step_ldr64_post {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldr .W64 .X64 false (.gpr rt) (.PostIndex (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hload : SepLoad64 a P v) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      (((s.writeReg64 (.gpr rn) (a + imm)).writeReg64 (.gpr rt) v).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldr64 (ea := a) (wb := some (.gpr rn, a + imm)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hload ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `str xt, [xn, #imm]`. -/
theorem step_str64_off {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.str .X64 (.gpr rt) (.Offset (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hrt : s.readReg64 (.gpr rt) = v)
    (hstore : SepStore64 (a + imm) v P P') (hk : k + 4#64 = k')
    (hnext : ∀ m : Memory, SepWP prog target_pc ((s.setPC (base + k')).setMem m) P' post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_str64 (ea := a + imm) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hrt hstore ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `str xt, [xn], #imm`. -/
theorem step_str64_post {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt rn : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.str .X64 (.gpr rt) (.PostIndex (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hrt : s.readReg64 (.gpr rt) = v)
    (hstore : SepStore64 a v P P') (hk : k + 4#64 = k')
    (hnext : ∀ m : Memory, SepWP prog target_pc
      (((s.writeReg64 (.gpr rn) (a + imm)).setPC (base + k')).setMem m) P' post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_str64 (ea := a) (wb := some (.gpr rn, a + imm)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) hrt hstore ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `str xt, [xn, xm, lsl #3]`. -/
theorem step_str64_reg_lsl3 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a b : BitVec 64} {rt rn rm : BitVec 5} {v : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.str .X64 (.gpr rt) (.RegOffset (.gpr rn) (.gpr rm) .UXTX 3)))
    (hrn : s.readReg64 (.gpr rn) = a) (hrm : s.readReg64 (.gpr rm) = b)
    (hrt : s.readReg64 (.gpr rt) = v)
    (hstore : SepStore64 (a + (b <<< 3)) v P P') (hk : k + 4#64 = k')
    (hnext : ∀ m : Memory, SepWP prog target_pc ((s.setPC (base + k')).setMem m) P' post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_str64 (ea := a + (b <<< 3)) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn, hrm, extendVal]) hrt hstore ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `stp xt1, xt2, [xn], #imm`. -/
theorem step_stp64_post {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P1 P2 : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt1 rt2 : Reg} {rn : BitVec 5} {v1 v2 : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.stp .W64 rt1 rt2 (.PostIndex (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hv1 : s.readReg64 rt1 = v1) (hv2 : s.readReg64 rt2 = v2)
    (hstore1 : SepStore64 a v1 P P1) (hstore2 : SepStore64 (a + 8#64) v2 P1 P2)
    (hk : k + 4#64 = k')
    (hnext : ∀ m : Memory, SepWP prog target_pc
      (((s.writeReg64 (.gpr rn) (a + imm)).setPC (base + k')).setMem m) P2 post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_stp64 (ea := a) (wb := some (.gpr rn, a + imm)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) rfl hv1 hv2 hstore1 hstore2 ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `ldp xt1, xt2, [xn], #imm`. -/
theorem step_ldp64_post {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt1 rt2 rn : BitVec 5} {v1 v2 : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.PostIndex (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a)
    (hload1 : SepLoad64 a P v1) (hload2 : SepLoad64 (a + 8#64) P v2) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      ((((s.writeReg64 (.gpr rn) (a + imm)).writeReg64 (.gpr rt1) v1).writeReg64 (.gpr rt2) v2).setPC
        (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldp64 (ea := a) (wb := some (.gpr rn, a + imm)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) rfl hload1 hload2 ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `ldp xt1, xt2, [xn]`. -/
theorem step_ldp64_off0 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt1 rt2 rn : BitVec 5} {v1 v2 : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) 0#64)))
    (hrn : s.readReg64 (.gpr rn) = a)
    (hload1 : SepLoad64 a P v1) (hload2 : SepLoad64 (a + 8#64) P v2) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      (((s.writeReg64 (.gpr rt1) v1).writeReg64 (.gpr rt2) v2).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldp64 (ea := a) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) rfl hload1 hload2 ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `ret` (`ret x30`). -/
theorem big_step_ret {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc t : BitVec 64}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.ret (.gpr 30#5)))
    (hrn : s.readReg64 (.gpr 30#5) = t)
    (hnext : SepWP prog target_pc (s.setPC t) P post oom) :
    SepWP prog target_pc s P post oom := by
  refine SepWP.step_pure (s' := s.setPC t) hpc hrun hfetch ?_ rfl hnext
  subst hrn
  cases s
  rfl

end SimdJson.Stage2
