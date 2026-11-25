import SimdJson.Proofs.StringFin.Head

/-!
# `.Lstring_slow`, escape path: from `.Lu_done` back to the caller

From the loop's final state (`sl_DoneInv`), `.Lu_done` writes the length prefix, the NUL and the
tape word and returns: `Inv` holds at the caller's control point for `pushString`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl inputOf byte index_facts pushString le32 firstBackslash)
open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)
open SimdJson.Proofs.NeonSteps (lane8)

set_option maxHeartbeats 1000000 in
theorem sf_exit (X : sl_Ctx) (cont : Ctl) (σ : S) (d : Data) (s : State)
    (hwf : X.c.WellFormed) (hcont : AfterScalar cont)
    (hinv : InvExceptPC X.base X.c X.entry cont σ d
      (s.writeReg64 .x2 (X.c.idx + BitVec.ofNat 64 (4 * σ.k))))
    (hk : σ.k < X.c.indices.size) (hq : X.c.indices[σ.k] = X.q)
    (hp : (inputOf X.c.input).idx.getD (σ.k - 1) 0 = X.p)
    (hroom : σ.str.size + 3 ≤ 3 * (X.p + 1))
    (hσ : X.σstr = σ.str) (hT : X.T0 = d.tape) (hctrl : X.ctrl0 = σ.ctrl)
    (hsp0 : X.sp0 = X.c.idx + BitVec.ofNat 64 (4 * (σ.k + 1))) (hsp1 : X.sp1 = s.readReg64 .x3)
    (hSref : Keeps [] s X.Sref)
    (out : List UInt8) (cf : Bool) (b : Nat) (hb : b = firstBackslash (inputOf X.c.input) X.q)
    (hret : RoutineReturns X.base X.c X.entry cont X.r (s.readReg64 .x30)
      (some (pushString { σ with k := σ.k + 1 } out cf b)))
    (S : State) (D : Data) (H : sl_DoneInv X S D out cf b) :
    Run X.base X.c X.entry X.r S (LiveMemory X.base X.c X.entry D) := by
  obtain ⟨base, c, entry, r, Sref, σstr, T0, sp0, sp1, ctrl0, p, q, R⟩ := X
  simp only at hwf hinv hk hq hp hroom hσ hT hctrl hsp0 hsp1 hSref hb hret H ⊢
  subst hσ hT hctrl hsp0 hsp1
  have hok := hinv.ok
  have hsz := hwf.size_lt_2GiB
  have hqs : q < c.input.size := by rw [← hq]; exact (index_facts c.input).2 σ.k hk
  have hlen : out.length + p + 1 ≤ q := H.len
  have hpq : p < q := by omega
  have hR : ∀ r : Reg, r ≠ .x2 → ((s.writeReg64 .x2 (c.idx + BitVec.ofNat 64 (4 * σ.k))).setPC
      (ctlPC base (inputOf c.input) cont)).readReg64 r = s.readReg64 r := by
    intro r h; rw [Arm64.State.readReg64_setPC, Arm64.State.readReg64_writeReg64_ne _ _ _ _ h]
  have hS : ∀ r : Reg, r ∉ sl_W → S.readReg64 r = s.readReg64 r := fun r hr =>
    (H.kv.2.2.1 r hr).trans (hSref.2.2.1 r (by simp))
  have hSv : ∀ i : BitVec 5, i ∉ sl_V → S.readVReg128 i = s.readVReg128 i := fun i hi =>
    (H.kv.2.2.2 i hi).trans (hSref.2.2.2 i)
  have hx4 : S.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) :=
    (hS .x4 (by simp)).trans ((hR .x4 (by decide)).symm.trans hinv.x4)
  have hx5 : S.readReg64 .x5 = c.strbuf + BitVec.ofNat 64 σ.str.size :=
    (hS .x5 (by simp)).trans ((hR .x5 (by decide)).symm.trans hinv.x5)
  have hx28 : S.readReg64 .x28 = c.strbuf :=
    (hS .x28 (by simp)).trans ((hR .x28 (by decide)).symm.trans hinv.x28)
  have hx19 : S.readReg64 .x19 = 0x2200000000000000#64 :=
    (hS .x19 (by simp)).trans ((hR .x19 (by decide)).symm.trans hinv.x19)
  have hx30 : S.readReg64 .x30 = s.readReg64 .x30 := hS .x30 (by simp)
  have hspS : S.sp = entry.sp - 432#64 := by
    rw [H.kv.2.1, hSref.2.1]; have := hinv.sp; simpa using this
  have hTr : σ.tape.size + 1 ≤ 2 * σ.k + 1 + 1 := by
    have := hok.tape_room
    rcases hcont with h | h | h <;> subst h <;> simp [pendingWords] at this <;> omega
  have hcap := hwf.tape_has_room
  have hdl : D.str.length = 3 * c.input.size + 64 := H.mem.sized.str
  have hstok := stateOk_string hcont hok hk out cf b p hp (by rw [hq]; omega) hroom (by rw [hq]; omega)
    (by rw [hb]; exact sl_fb_le c q (by omega))
    (by rw [hq, hb]; exact sf_fb_free (inputOf c.input) _ q (Nat.le_refl _))
  unfold Run
  refine sf_done_steps base c entry D S σ.str.size out.length σ.tape.size H.pc H.kv.1 H.x14 hx5 hx28
    hx19 hx4 hspS hinv.sp_aligned (by omega) (by omega) (by omega) (by omega) ?_
  intro S' hpc' hrun' hsp' hregs' hv' h2' h3' h4' h5'
  refine hret _ S' ?_ (by rw [hpc', hx30])
  refine inv_after_string hcont hinv hstok ?sized hrun' (by rw [hsp', H.kv.2.1, hSref.2.1]) ?regs ?vr ?x2 ?x4 ?x5
    ?x8 ?v25 rfl rfl ?tape ?str
  case sized =>
    refine ⟨?_, H.mem.sized.low, H.mem.sized.gapA, H.mem.sized.gapB⟩
    simp only
    rw [ByteSlice.write8_length _ _ _ (by rw [ByteSlice.write32_length _ _ _ (by omega)]; omega),
      ByteSlice.write32_length _ _ _ (by omega)]
    exact H.mem.sized.str
  case regs =>
    intro r hr
    by_cases h3 : r = .x3
    · subst h3; rw [h3', H.mem.spill1]
    · rw [hregs' r ?_, hS r ?_]
      · intro hm; apply hr; simp only [sl_W, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with h | h | h | h | h | h | h | h | h | h <;> simp_all
      · intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        rcases hm with h | h | h | h | h | h | h <;> simp_all
  case vr =>
    intro i hi
    rw [hv' i, hSv i hi]
  case x2 =>
    rw [h2', H.mem.spill0]; simp [pushString]
  case x4 =>
    rw [h4']; simp only [pushString, Array.size_push]
    rw [show 8 * (σ.tape.size + 1) = 8 * σ.tape.size + 8 by omega, ← ofs]
  case x5 =>
    rw [h5']; simp only [pushString, Array.size_append, List.size_toArray, List.length_append,
      le32, List.length_cons, List.length_nil]
    rw [show (1#64) = BitVec.ofNat 64 1 from rfl, ofs]
    congr 2; omega
  case x8 =>
    rw [hregs' .x8 (by simp)]
    simp only [pushString]
    rcases H.found with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · have h1' : b < c.input.size := h1
      left; refine ⟨h1', ?_⟩; rw [h2]; simp; omega
    · right; exact ⟨h1, h2⟩
  case v25 =>
    show _ ↔ Low _
    rw [hv' 25#5, H.v25]
    simp only [pushString]
  case tape =>
    intro i hi h1
    simp only [pushString, Array.size_push] at hi ⊢
    by_cases he : i = σ.tape.size
    · subst he; simp [u64Set]
    · have hl : i < σ.tape.size := by omega
      simp only [u64Set, if_neg he, Array.getElem_push_lt hl]
      rw [H.mem.tape]
      exact hinv.tape i hl h1
  case str =>
    intro i hi
    simp only [pushString] at hi ⊢
    exact sf_str D.str σ.str out H.mem.pre H.mem.out (by omega) (by omega) i hi

end SimdJson.Stage2
