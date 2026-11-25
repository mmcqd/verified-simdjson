import SimdJson.Proofs.ObjNum.ShortTail
import SimdJson.Proofs.ObjNum.Decodes2

/-!
# Numbers in objects: around an inline conversion

For a scan result `.el sig e q` (the conversion `elFast`), at each of the three sites:

* `on_el_zero`: the zero label (`lsl x14, x11, #63; stp x26, x14, [x4], #16`, `sig = 0`);
* `on_el_slow`: the slow label (`mov x10, x13; bl .Leisel_lemire_fast`, then the site's way on,
  given `hEl`);
* `on_el_done`: after the inline conversion wrote its two words.

Each hands the number to `OnFinAt q k`: what the site does at `base + k` with the number's
words written.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan FastScan isTerminator signBit elFast elSlow
  elInline)
open SimdJson.Stage2.NumMant (numRd negBit)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

/-- What the site does at `base + k` once the number's two words are written. -/
def OnFinAt (base : BitVec 64) (c : Call) (entry : State) (p : Nat) (σ : S)
    (r : Option (Array UInt64 × Array UInt8)) (q : Nat) (k : BitVec 64) : Prop :=
  ∀ (dn : DomNumber) (d' : Data) (t : State), fastNumber (inputOf c.input) (numRd c) p = .emit dn q →
    InvExceptPC base c entry .objCont (pushNumber σ dn) d' t → t.pc = base + k →
    Run base c entry r t (LiveMemory base c entry d')

/-- A `b` on to another such point. -/
theorem on_finat_b {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} {q : Nat} {k o k' : BitVec 64}
    (hf : (machineCode base).fetch (base + k) = some (.b o)) (ho : base + k + o = base + k')
    (h : OnFinAt base c entry p σ r q k') : OnFinAt base c entry p σ r q k := by
  intro dn d' t hf' hinv hpc
  have hrun : t.status = .Running := by simpa [InvExceptPC] using hinv.running
  unfold Run
  refine step_b hpc hrun hf ?_
  rw [ho]
  exact h dn d' _ hf' (on_keep (Or.inr (Or.inl rfl)) hinv (by simp [hrun]) (by simp)
    (fun r _ => by simp) (fun i _ => by simp)) (by simp)

/-- The fast parser's result for `.el`. -/
theorem on_el_emit (c : Call) (p sig q : Nat) (e : Int)
    (hscan : fastScan (numRd c) p = .el sig e q) :
    fastNumber (inputOf c.input) (numRd c) p =
      match elFast (inputOf c.input) p (numRd c p == 0x2d) sig e with
      | some bits => .emit (.double bits) q
      | none => .fail := by
  simp only [fastNumber, hscan] <;> rfl

/-- **The zero label**: `lsl x14, x11, #63; stp x26, x14, [x4], #16`, then `OnFinAt` at
    `k + 8`. -/
theorem on_el_zero {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} {d : Data} {s : State} {sig q : Nat} {e : Int}
    (k : BitVec 64) (hS : OnSetup base c entry p σ r)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hscan : fastScan (numRd c) p = .el sig e q) (hsig0 : sig = 0)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.bitfield .W64 .UBFM (.gpr 14#5) (.gpr 11#5) 1 0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.stp .W64 (.gpr 26#5) (.gpr 14#5) (.PostIndex (.gpr 4#5) 16#64)))
    (hfin : OnFinAt base c entry p σ r q (k + 8#64)) :
    ∀ s' : State, s'.pc = base + k → KeepsVT [] [] s s' →
      SepWP (machineCode base) (returnAddress entry) s' (LiveMemory base c entry d)
        (FinalPost c entry r) := by
  intro s' hpc hk
  obtain ⟨hrun, hsp, hregs, hv⟩ := hk
  have hinv' : InvExceptPC base c entry .objCont σ d s' :=
    on_keep (Or.inr (Or.inl rfl)) hinv hrun hsp (fun r _ => hregs r (by simp)) (fun i _ => hv i (by simp))
  have hx11' : s'.readReg64 .x11 = if (numRd c p == 0x2d) = true then 1#64 else 0#64 := by
    rw [hregs _ (by simp), hx11]; rfl
  have hx26 : s'.readReg64 .x26 = 0x6400000000000000#64 := by
    have := hinv'.x26; simpa [InvExceptPC] using this
  have hf := on_el_emit c p sig q e hscan
  have hel : elFast (inputOf c.input) p (numRd c p == 0x2d) sig e =
      some (UInt64.ofNat (signBit (numRd c p == 0x2d))) := by
    simp [elFast, hsig0]
  rw [hel] at hf
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [sign_zero]
  refine on_stp_push base c entry σ d _ (k + 4#64) 26#5 14#5
    (.double (UInt64.ofNat (signBit (numRd c p == 0x2d)))) hS.wf ?_ hS.room (by simp)
    (by simp [hrun]) hf1 (by rw [on_tag_double]; regs_simp [hx26]) (by regs_simp []; rfl) ?_
  · refine on_keep (Or.inr (Or.inl rfl)) hinv' (by simp [hrun]) (by simp) (fun r hr => ?_)
      (fun i _ => by simp)
    have : r ≠ .x14 := by intro h; subst h; simp at hr
    simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ this]
  · intro t ht hinvt _
    exact hfin _ _ t hf hinvt (by rw [ht, BitVec.add_assoc]; rfl)

/-- **The slow label**: `mov x10, x13; bl .Leisel_lemire_fast`; the routine returns to
    `k + 8`. -/
theorem on_el_slow (hEl : ElRoutineStatement) {base : BitVec 64} {c : Call} {entry : State}
    {p : Nat} {σ : S} {r : Option (Array UInt64 × Array UInt8)} {d : Data} {s : State}
    {sig q : Nat} {e : Int} (k o3 : BitVec 64) (hS : OnSetup base c entry p σ r)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hx11 : s.readReg64 .x11 = negBit (numRd c) p)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e)
    (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63) (hsig : sig < 2 ^ 64)
    (hscan : fastScan (numRd c) p = .el sig e q) (hpos : 0 < sig) (hnone : elInline sig e = none)
    (hf0 : (machineCode base).fetch (base + k) =
      some (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 13#5) .LSL 0))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) = some (.bl o3))
    (ho3 : base + (k + 4#64) + o3 = base + Stage2Labels.eisel_lemire_fast)
    (hfin : OnFinAt base c entry p σ r q (k + 8#64)) :
    ∀ s' : State, s'.pc = base + k → KeepsVT [.x10, .x12, .x15] [0#5] s s' →
      SepWP (machineCode base) (returnAddress entry) s' (LiveMemory base c entry d)
        (FinalPost c entry r) := by
  intro s' hpc hk
  obtain ⟨hrun, hsp, hregs, hv⟩ := hk
  have hinv' : InvExceptPC base c entry .objCont σ d s' :=
    on_keep (Or.inr (Or.inl rfl)) hinv hrun hsp
      (fun r hr => hregs r (by
        intro h; apply hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h]))
      (fun i hi => hv i (by intro h; simp at h; subst h; simp at hi))
  have h9 : s'.readReg64 .x9 = BitVec.ofNat 64 p := by rw [hregs _ (by simp)]; exact hx9
  have h11 : s'.readReg64 .x11 = if (numRd c p == 0x2d) = true then 1#64 else 0#64 := by
    rw [hregs _ (by simp), hx11]; rfl
  have h13 : s'.readReg64 .x13 = BitVec.ofInt 64 e := by rw [hregs _ (by simp)]; exact hx13
  have h14 : s'.readReg64 .x14 = BitVec.ofNat 64 sig := by rw [hregs _ (by simp)]; exact hx14
  have hf := on_el_emit c p sig q e hscan
  have hel : elFast (inputOf c.input) p (numRd c p == 0x2d) sig e =
      elSlow (inputOf c.input) p (numRd c p == 0x2d) sig e := by
    simp [elFast, hnone, Nat.pos_iff_ne_zero.mp hpos]
  rw [hel] at hf
  wp_step
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine step_bl (by simp) (by simp [hrun]) hf1 ?_
  rw [ho3]
  refine hEl base c entry .objCont σ d _ r p sig e (numRd c p == 0x2d) hS.wf (Or.inr (Or.inl rfl))
    ?_ (by simp) hS.room hS.hp (by regs_simp [h9]) hsig (by regs_simp [h14]) he1 he2
    (by regs_simp [h13]) (by regs_simp [h11]) ?_
  · refine on_keep (Or.inr (Or.inl rfl)) hinv' (by simp [hrun]) (by simp) (fun r hr => ?_)
      (fun i _ => by simp)
    have h30 : r ≠ .x30 := by intro h; subst h; simp at hr
    have h10 : r ≠ .x10 := by intro h; subst h; simp at hr
    simp [Arm64.State.readReg64_writeReg64_ne _ _ _ _ h30,
      Arm64.State.readReg64_writeReg64_ne _ _ _ _ h10]
  · cases hsl : elSlow (inputOf c.input) p (numRd c p == 0x2d) sig e with
    | none =>
      rw [hsl] at hf
      have h0 := on_fast c p hS.wf hS.hp
      rw [hf] at h0
      exact hS.r_none h0
    | some bits =>
      rw [hsl] at hf
      intro d' t hinvt hpct
      refine hfin _ d' t hf hinvt ?_
      rw [hpct]; regs_simp []; bv_omega

/-- **After the inline conversion** wrote its two words. -/
theorem on_el_done {base : BitVec 64} {c : Call} {entry : State} {p : Nat} {σ : S}
    {r : Option (Array UInt64 × Array UInt8)} {d : Data} {s : State} {sig q : Nat} {e : Int}
    (kd : BitVec 64) (hS : OnSetup base c entry p σ r)
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hscan : fastScan (numRd c) p = .el sig e q) (hpos : 0 < sig) (bits : Nat)
    (hin : elInline sig e = some bits)
    (hfin : OnFinAt base c entry p σ r q kd) :
    ∀ s' : State, s'.pc = base + kd → KeepsVT [.x4, .x10, .x12, .x14, .x15] [0#5] s s' →
      s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (σ.tape.size + 2)) →
      SepWP (machineCode base) (returnAddress entry) s'
        (LiveMemory base c entry { d with tape := (u64Set (u64Set d.tape σ.tape.size
          0x6400000000000000#64) (σ.tape.size + 1)
          (BitVec.ofNat 64 (signBit (numRd c p == 0x2d) + bits))) }) (FinalPost c entry r) := by
  intro s' hpc hk h4
  obtain ⟨hrun, hsp, hregs, hv⟩ := hk
  have hf := on_el_emit c p sig q e hscan
  have hel : elFast (inputOf c.input) p (numRd c p == 0x2d) sig e =
      some (UInt64.ofNat (signBit (numRd c p == 0x2d) + bits)) := by
    simp [elFast, hin, Nat.pos_iff_ne_zero.mp hpos]
  rw [hel] at hf
  have hinv' := inv_push (.double (UInt64.ofNat (signBit (numRd c p == 0x2d) + bits)))
    (Or.inr (Or.inl rfl)) hinv hS.room hrun hsp
    (fun r hr => hregs r (by
      intro h; apply hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with h | h | h | h | h <;> simp [h]))
    (fun i hi => hv i (by intro h; simp at h; subst h; simp at hi)) h4
  exact hfin _ _ s' hf hinv' hpc

end SimdJson.Stage2
