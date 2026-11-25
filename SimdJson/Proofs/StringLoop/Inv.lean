import SimdJson.Proofs.StringLoop.USur
import SimdJson.Proofs.SlowString.Bound

/-!
# The escape loop: the invariants at `.Lu_seg`, `.Lu_u_loop` and `.Lu_done`

`sl_Ctx` fixes the call, the reference state `Sref` (registers the loop does not write), the
model's string buffer and flag before the string, the positions `p`, `q`, and the result `R` of
`slowString`; `sl_Ok` collects the facts about them. `sl_SegInv` / `sl_UInv` are the states at
`.Lu_seg` / `.Lu_u_loop` for a call of `slowSeg` / `slowU` whose value is `R`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Stage2.NumMant (numRd)
open SimdJson.Model.Stage2 (inputOf firstBackslash slowSeg slowU slowSegIn slowUIn)

/-- The registers the escape loop writes, and its vector registers. -/
abbrev sl_W : List Reg := [.x2, .x3, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15]
abbrev sl_V : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 25#5]

structure sl_Ctx where
  base : BitVec 64
  c : Call
  entry : State
  r : Option (Array UInt64 × Array UInt8)
  Sref : State
  σstr : Array UInt8
  T0 : Nat → BitVec 64
  sp0 : BitVec 64
  sp1 : BitVec 64
  ctrl0 : Bool
  p : Nat
  q : Nat
  R : Option (List UInt8 × Bool × Nat)

/-- What the loop ends with, at `.Lu_done`. -/
structure sl_DoneInv (X : sl_Ctx) (S : State) (D : Data) (out : List UInt8) (cf : Bool) (b : Nat) : Prop where
  pc : S.pc = X.base + 0x1cd0#64
  kv : KeepsV sl_W sl_V X.Sref S
  x14 : S.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length)
  found : sl_Found X.c b (S.readReg64 .x8) (S.readReg64 .x9)
  v25 : Low (S.readVReg128 25#5) ↔ (X.ctrl0 || cf) = true
  mem : sl_Mem X.c X.σstr out X.T0 X.sp0 X.sp1 D
  len : out.length + X.p + 1 ≤ X.q

structure sl_Ok (X : sl_Ctx) : Prop where
  wf : X.c.WellFormed
  x0 : X.Sref.readReg64 .x0 = X.c.buf
  x1 : X.Sref.readReg64 .x1 = X.c.buf + BitVec.ofNat 64 X.c.input.size
  x5 : X.Sref.readReg64 .x5 = X.c.strbuf + BitVec.ofNat 64 X.σstr.size
  x6 : X.Sref.readReg64 .x6 = X.c.bitmap
  x7 : X.Sref.readReg64 .x7 = X.c.tables
  sp : X.Sref.sp = X.entry.sp - 432#64
  align : X.entry.sp &&& 0xf#64 = 0#64
  x18 : X.Sref.readReg64 .x18 = X.entry.readReg64 .x18
  vregs : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → X.Sref.readVReg128 i = X.entry.readVReg128 i
  pq : X.p < X.q
  qs : X.q < X.c.input.size
  room : X.σstr.size + 3 ≤ 3 * (X.p + 1)
  some : ∀ out cf b (S : State) (D : Data), X.R = some (out, cf, b) → sl_DoneInv X S D out cf b →
    Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D)
  none : X.R = none → X.r = none

/-- The state at `.Lu_seg` for `slowSeg … fuel i b out cf = R`. -/
structure sl_SegInv (X : sl_Ctx) (fuel : Nat) (S : State) (D : Data) (i b : Nat) (out : List UInt8)
    (cf : Bool) : Prop where
  pc : S.pc = X.base + 0x1a14#64
  kv : KeepsV sl_W sl_V X.Sref S
  x11 : S.readReg64 .x11 = X.c.buf + BitVec.ofNat 64 X.q
  x12 : S.readReg64 .x12 = X.c.buf + BitVec.ofNat 64 i
  x14 : S.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length)
  found : sl_Found X.c b (S.readReg64 .x8) (S.readReg64 .x9)
  v25 : Low (S.readVReg128 25#5) ↔ (X.ctrl0 || cf) = true
  mem : sl_Mem X.c X.σstr out X.T0 X.sp0 X.sp1 D
  ib : i ≤ b
  iq : i ≤ X.q
  len : out.length + X.p + 1 ≤ i
  quote : numRd X.c X.q = 0x22 ∨ X.q ≤ b
  inb : slowSegIn (inputOf X.c.input) (numRd X.c) X.q fuel i b = true
  hfuel : X.q + 2 - i ≤ fuel
  res : slowSeg (inputOf X.c.input) (numRd X.c) X.q fuel i b out cf = X.R

/-- The state at `.Lu_u_loop` for `slowU … fuel i out cf = R`. -/
structure sl_UInv (X : sl_Ctx) (fuel : Nat) (S : State) (D : Data) (i : Nat) (out : List UInt8)
    (cf : Bool) : Prop where
  pc : S.pc = X.base + 0x1b28#64
  kv : KeepsV sl_W sl_V X.Sref S
  x11 : S.readReg64 .x11 = X.c.buf + BitVec.ofNat 64 X.q
  x12 : S.readReg64 .x12 = X.c.buf + BitVec.ofNat 64 i
  x13 : S.readReg64 .x13 = X.c.tables + 768#64
  x14 : S.readReg64 .x14 = X.c.strbuf + BitVec.ofNat 64 (X.σstr.size + 4 + out.length)
  v25 : Low (S.readVReg128 25#5) ↔ (X.ctrl0 || cf) = true
  mem : sl_Mem X.c X.σstr out X.T0 X.sp0 X.sp1 D
  iq : i + 2 ≤ X.q
  len : out.length + X.p + 1 ≤ i
  quote : numRd X.c X.q = 0x22
  inb : slowUIn (inputOf X.c.input) (numRd X.c) X.q fuel i = true
  hfuel : X.q + 1 - i ≤ fuel
  res : slowU (inputOf X.c.input) (numRd X.c) X.q fuel i out cf = X.R

/-- One stretch after a state of the loop. -/
theorem sl_kv_k {X : sl_Ctx} {S S' : State} {L : List Reg} (h : KeepsV sl_W sl_V X.Sref S)
    (h' : Keeps L S S') (hL : ∀ r, r ∈ L → r ∈ sl_W) : KeepsV sl_W sl_V X.Sref S' :=
  sl_kv_comp h (sl_kv_of_k (vs := []) h') (fun r h => h) hL (fun i h => h) (fun i h => by simp at h)

theorem sl_kv_kv {X : sl_Ctx} {S S' : State} {L : List Reg} {M : List (BitVec 5)}
    (h : KeepsV sl_W sl_V X.Sref S) (h' : KeepsV L M S S') (hL : ∀ r, r ∈ L → r ∈ sl_W)
    (hM : ∀ i, i ∈ M → i ∈ sl_V) : KeepsV sl_W sl_V X.Sref S' :=
  sl_kv_comp h h' (fun r h => h) hL (fun i h => h) hM

/-- `.Lfail` from a loop state. -/
theorem sl_fail {X : sl_Ctx} (hX : sl_Ok X) {S : State} {D : Data} (hkv : KeepsV sl_W sl_V X.Sref S)
    (hpc : S.pc = X.base + Stage2Labels.fail) (hD : D.WellSized X.c) (hR : X.R = none) :
    Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D) := by
  rw [hX.none hR]
  refine fail_exit X.base X.c X.entry D S hpc hkv.1 (by rw [hkv.2.1, hX.sp]) hX.align
    (by rw [hkv.2.2.1 _ (by simp)]; exact hX.x18) (fun i h1 h2 => ?_) hD
  rw [hkv.2.2.2 i ?_]
  · exact hX.vregs i h1 h2
  · intro hm
    simp only [sl_V, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h | h | h | h <;> subst h <;> simp at h1 h2

end SimdJson.Stage2
