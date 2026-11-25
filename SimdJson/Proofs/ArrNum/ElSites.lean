import SimdJson.Proofs.ArrNum.ElPaths

/-!
# The array number handler: the three inline Eisel–Lemire sites

`21:` (`0x594`, after `,`), `22:` (`0x7b8`, after `]`), `23:` (`0x850`, after another
terminator), each with its zero and slow labels, then the site's continuation: `27:` (the comma
tail at `0x60c`), `28:` (`add x2, x2, #4; b .Larr_close` at `0x830`), or `b .Larray_continue`.
Together they compute `elFast` (`an_el_model`): `none` means the routine failed.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan fastMant isTerminator isExpChar FastScan FastResult
  signBit elFast elSlow elInline)
open SimdJson.Stage2.NumMant (numRd numRd_lt NumKeeps negBit)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

/-! ## The three continuations after a number the fast parser emitted -/

theorem an_join_comma {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) (dn : DomNumber) (q : Nat) (hq : numRd c q = 0x2c)
    (hF : fastNumber (inputOf c.input) (numRd c) p = .emit dn q) (d' : Data) (t : State)
    (hinv : InvExceptPC base c entry .arrCont (pushNumber σ dn) d' t)
    (hpc : t.pc = base + 0x60c#64) :
    Run base c entry r t (LiveMemory base c entry d') := by
  have hok := hctx.inv.ok
  have hN := (an_next_emit c hctx.wf σ p dn q hok.k_pos hok.k_le (hok.value_at p (Or.inl rfl))
    hctx.p_lt hF).1
  exact an_after_comma base c entry σ d' t r 0x60c#64 p dn q hctx.wf hctx.cls hpc
    (by simpa using stage2_fetch base an_decode_0x60c)
    (by simpa using stage2_fetch base an_decode_0x610)
    (by simpa using stage2_fetch base an_decode_0x614)
    (by simpa using stage2_fetch base an_decode_0x618)
    (by simpa using stage2_fetch base an_decode_0x61c)
    (by simpa using stage2_fetch base an_decode_0x620)
    (by simpa using stage2_fetch base an_decode_0x624) hinv hN hq hctx.res hctx.cont

theorem an_join_close {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) (dn : DomNumber) (q : Nat) (hq : numRd c q = 0x5d)
    (hF : fastNumber (inputOf c.input) (numRd c) p = .emit dn q) (d' : Data) (t : State)
    (hinv : InvExceptPC base c entry .arrCont (pushNumber σ dn) d' t)
    (hpc : t.pc = base + 0x830#64) :
    Run base c entry r t (LiveMemory base c entry d') := by
  have hok := hctx.inv.ok
  have hN := (an_next_emit c hctx.wf σ p dn q hok.k_pos hok.k_le (hok.value_at p (Or.inl rfl))
    hctx.p_lt hF).1
  exact an_after_close base c entry σ d' t r 0x830#64 _ p dn q hctx.wf hctx.cls hpc
    (by simpa using stage2_fetch base an_decode_0x830)
    (by simpa using stage2_fetch base an_decode_0x834) (by simp [Stage2Labels.arr_close])
    hinv hN hq hctx.res hctx.cont

theorem an_join_cont {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s₀ : State} {r : Option (Array UInt64 × Array UInt8)} {p : Nat}
    (hctx : AnCtx base c entry σ d s₀ r p) (dn : DomNumber) (q : Nat)
    (hF : fastNumber (inputOf c.input) (numRd c) p = .emit dn q) (d' : Data) (t : State)
    (hinv : InvExceptPC base c entry .arrCont (pushNumber σ dn) d' t)
    (hpc : t.pc = base + Stage2Labels.array_continue) :
    Run base c entry r t (LiveMemory base c entry d') := by
  have hok := hctx.inv.ok
  have hN := (an_next_emit c hctx.wf σ p dn q hok.k_pos hok.k_le (hok.value_at p (Or.inl rfl))
    hctx.p_lt hF).1
  refine an_after_cont base c entry σ d' t r p dn hctx.wf hctx.cls hinv hpc ?_ hctx.res hctx.cont
  rcases hN with ⟨h, _, _⟩ | ⟨h, hk'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, hk'⟩

/-! ## The sites -/

/-- What an inline site needs about where it continues: the number is `elFast`'s. -/
def AnElJoin (base : BitVec 64) (c : Call) (entry : State) (σ : S)
    (r : Option (Array UInt64 × Array UInt8)) (p sig : Nat) (e : Int) (jpc : BitVec 64) : Prop :=
  ∀ (bits : UInt64) (d' : Data) (t : State),
    elFast (inputOf c.input) p (numRd c p == 0x2d) sig e = some bits →
    InvExceptPC base c entry .arrCont (pushNumber σ (.double bits)) d' t → t.pc = jpc →
    Run base c entry r t (LiveMemory base c entry d')

set_option maxHeartbeats 1000000 in
theorem an_el21 (hEl : ElRoutineStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (s : State) (sig : Nat) (e : Int)
    (hpc : s.pc = base + 0x594#64) (hk : AnKeeps s₀ s)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hnone : elFast (inputOf c.input) p (numRd c p == 0x2d) sig e = none → r = none)
    (hJ : AnElJoin base c entry σ r p sig e (base + 0x60c#64)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hi := an_inv_cont hctx hk
  have h4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    have := hi.x4; simpa using this
  have h26 : s.readReg64 .x26 = 0x6400000000000000#64 := by have := hi.x26; simpa using this
  have h27 : s.readReg64 .x27 = c.tables + 1952#64 := by have := hi.x27; simpa using this
  have hroom := hctx.room
  have hcap := hctx.wf.tape_has_room
  have hkn : σ.k ≤ c.indices.size := hctx.inv.ok.k_le
  refine el_inline_arr21 base c entry d s sig e (numRd c p == 0x2d) σ.tape.size hpc hk.1 hx14 hsig
    hx13 he1 he2 (by rw [hx11]; rfl) h27 h26 h4 (by omega) ?_ ?_ ?_
  · intro h0 s' hpc' hkv
    subst h0
    exact an_el_zero base c entry σ d s₀ r p hctx s' 0x7a0#64 _ (base + 0x60c#64) hpc'
      (an_keeps_el hk hkv (by simp) (by simp)) (by rw [hkv.2.2.1 .x11 (by simp)]; exact hx11)
      (by simpa using stage2_fetch base an_decode_0x7a0)
      (by simpa using stage2_fetch base an_decode_0x7a4)
      (by simpa using stage2_fetch base an_decode_0x7a8) (by bv_omega)
      (fun d' t' hi' hp' => hJ _ d' t' (an_elFast_zero _ _ _ _) hi' hp')
  · intro hpos hin s' hpc' hkv
    have hS := an_elFast_slow (inputOf c.input) p (numRd c p == 0x2d) sig e hpos hin
    exact an_el_slow hEl base c entry σ d s₀ r p hctx s' 0x7ac#64 _ _ (base + 0x60c#64) sig e
      hpc' (an_keeps_el hk hkv (by simp) (by simp)) (by rw [hkv.2.2.1 .x14 (by simp)]; exact hx14)
      hsig (by rw [hkv.2.2.1 .x13 (by simp)]; exact hx13) he1 he2
      (by rw [hkv.2.2.1 .x11 (by simp)]; exact hx11)
      (by simpa using stage2_fetch base an_decode_0x7ac)
      (by simpa using stage2_fetch base an_decode_0x7b0)
      (by simpa using stage2_fetch base an_decode_0x7b4) (by simp only [Stage2Labels.eisel_lemire_fast]; bv_omega)
      (by bv_omega) (fun h => hnone (hS.trans h))
      (fun bits d' t' hb hi' hp' => hJ bits d' t' (hS.trans hb) hi' hp')
  · intro hpos bits hb s' hpc' hkv h4'
    exact hJ _ _ s' (an_elFast_inline _ _ _ _ _ _ hpos hb) (an_el_done hctx _ hk hkv h4') hpc'

set_option maxHeartbeats 1000000 in
theorem an_el22 (hEl : ElRoutineStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (s : State) (sig : Nat) (e : Int)
    (hpc : s.pc = base + 0x7b8#64) (hk : AnKeeps s₀ s)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hnone : elFast (inputOf c.input) p (numRd c p == 0x2d) sig e = none → r = none)
    (hJ : AnElJoin base c entry σ r p sig e (base + 0x830#64)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hi := an_inv_cont hctx hk
  have h4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    have := hi.x4; simpa using this
  have h26 : s.readReg64 .x26 = 0x6400000000000000#64 := by have := hi.x26; simpa using this
  have h27 : s.readReg64 .x27 = c.tables + 1952#64 := by have := hi.x27; simpa using this
  have hroom := hctx.room
  have hcap := hctx.wf.tape_has_room
  have hkn : σ.k ≤ c.indices.size := hctx.inv.ok.k_le
  refine el_inline_arr22 base c entry d s sig e (numRd c p == 0x2d) σ.tape.size hpc hk.1 hx14 hsig
    hx13 he1 he2 (by rw [hx11]; rfl) h27 h26 h4 (by omega) ?_ ?_ ?_
  · intro h0 s' hpc' hkv
    subst h0
    exact an_el_zero base c entry σ d s₀ r p hctx s' 0x838#64 _ (base + 0x830#64) hpc'
      (an_keeps_el hk hkv (by simp) (by simp)) (by rw [hkv.2.2.1 .x11 (by simp)]; exact hx11)
      (by simpa using stage2_fetch base an_decode_0x838)
      (by simpa using stage2_fetch base an_decode_0x83c)
      (by simpa using stage2_fetch base an_decode_0x840) (by bv_omega)
      (fun d' t' hi' hp' => hJ _ d' t' (an_elFast_zero _ _ _ _) hi' hp')
  · intro hpos hin s' hpc' hkv
    have hS := an_elFast_slow (inputOf c.input) p (numRd c p == 0x2d) sig e hpos hin
    exact an_el_slow hEl base c entry σ d s₀ r p hctx s' 0x844#64 _ _ (base + 0x830#64) sig e
      hpc' (an_keeps_el hk hkv (by simp) (by simp)) (by rw [hkv.2.2.1 .x14 (by simp)]; exact hx14)
      hsig (by rw [hkv.2.2.1 .x13 (by simp)]; exact hx13) he1 he2
      (by rw [hkv.2.2.1 .x11 (by simp)]; exact hx11)
      (by simpa using stage2_fetch base an_decode_0x844)
      (by simpa using stage2_fetch base an_decode_0x848)
      (by simpa using stage2_fetch base an_decode_0x84c) (by simp only [Stage2Labels.eisel_lemire_fast]; bv_omega)
      (by bv_omega) (fun h => hnone (hS.trans h))
      (fun bits d' t' hb hi' hp' => hJ bits d' t' (hS.trans hb) hi' hp')
  · intro hpos bits hb s' hpc' hkv h4'
    exact hJ _ _ s' (an_elFast_inline _ _ _ _ _ _ hpos hb) (an_el_done hctx _ hk hkv h4') hpc'

set_option maxHeartbeats 1000000 in
theorem an_el23 (hEl : ElRoutineStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s₀ : State) (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (hctx : AnCtx base c entry σ d s₀ r p) (s : State) (sig : Nat) (e : Int)
    (hpc : s.pc = base + 0x850#64) (hk : AnKeeps s₀ s)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hnone : elFast (inputOf c.input) p (numRd c p == 0x2d) sig e = none → r = none)
    (hJ : AnElJoin base c entry σ r p sig e (base + Stage2Labels.array_continue)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hi := an_inv_cont hctx hk
  have h4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    have := hi.x4; simpa using this
  have h26 : s.readReg64 .x26 = 0x6400000000000000#64 := by have := hi.x26; simpa using this
  have h27 : s.readReg64 .x27 = c.tables + 1952#64 := by have := hi.x27; simpa using this
  have hroom := hctx.room
  have hcap := hctx.wf.tape_has_room
  have hkn : σ.k ≤ c.indices.size := hctx.inv.ok.k_le
  refine el_inline_arr23 base c entry d s sig e (numRd c p == 0x2d) σ.tape.size hpc hk.1 hx14 hsig
    hx13 he1 he2 (by rw [hx11]; rfl) h27 h26 h4 (by omega) ?_ ?_ ?_
  · intro h0 s' hpc' hkv
    subst h0
    exact an_el_zero base c entry σ d s₀ r p hctx s' 0x8cc#64 _ (base + Stage2Labels.array_continue) hpc'
      (an_keeps_el hk hkv (by simp) (by simp)) (by rw [hkv.2.2.1 .x11 (by simp)]; exact hx11)
      (by simpa using stage2_fetch base an_decode_0x8cc)
      (by simpa using stage2_fetch base an_decode_0x8d0)
      (by simpa using stage2_fetch base an_decode_0x8d4)
      (by simp only [Stage2Labels.array_continue]; bv_omega)
      (fun d' t' hi' hp' => hJ _ d' t' (an_elFast_zero _ _ _ _) hi' hp')
  · intro hpos hin s' hpc' hkv
    have hS := an_elFast_slow (inputOf c.input) p (numRd c p == 0x2d) sig e hpos hin
    exact an_el_slow hEl base c entry σ d s₀ r p hctx s' 0x8d8#64 _ _ (base + Stage2Labels.array_continue) sig e
      hpc' (an_keeps_el hk hkv (by simp) (by simp)) (by rw [hkv.2.2.1 .x14 (by simp)]; exact hx14)
      hsig (by rw [hkv.2.2.1 .x13 (by simp)]; exact hx13) he1 he2
      (by rw [hkv.2.2.1 .x11 (by simp)]; exact hx11)
      (by simpa using stage2_fetch base an_decode_0x8d8)
      (by simpa using stage2_fetch base an_decode_0x8dc)
      (by simpa using stage2_fetch base an_decode_0x8e0) (by simp only [Stage2Labels.eisel_lemire_fast]; bv_omega)
      (by simp only [Stage2Labels.array_continue]; bv_omega) (fun h => hnone (hS.trans h))
      (fun bits d' t' hb hi' hp' => hJ bits d' t' (hS.trans hb) hi' hp')
  · intro hpos bits hb s' hpc' hkv h4'
    have hi' := an_el_done hctx (signBit (numRd c p == 0x2d) + bits) hk hkv h4'
    refine step_b hpc' hkv.1 (by simpa using stage2_fetch base an_decode_0x8c8) ?_
    exact hJ _ _ _ (an_elFast_inline _ _ _ _ _ _ hpos hb) (an_except_setPC _ hi')
      (by simp [Stage2Labels.array_continue, BitVec.add_assoc])

end SimdJson.Stage2
