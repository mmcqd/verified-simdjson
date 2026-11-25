import SimdJson.Proofs.ObjNum.Pure

/-!
# Numbers in objects: `.Lobj_close` reached with every index entry consumed

After a number that ran into the padding and is followed (in the padding) by `}`, the code
skips one more index entry (`add x2, x2, #4`) and branches to `.Lobj_close`. There `x2` is past
the end of the indices: `.Lobj_close` writes its two tape words (there is room) and
`.Lscope_end`'s `cmp x2, x3; b.hi .Lfail` rejects.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 2000000 in
/-- **`.Lobj_close` with `x2` one entry past the end of the indices fails.** The machine state
    `s` differs from a state `t` with `InvExceptPC` at `.objCont` (model state `σ₁`, every index
    entry consumed) only in `x2` (and its `pc`). -/
theorem on_close_limit {base : BitVec 64} {c : Call} {entry : State} {σ₁ : S} {d : Data}
    {s t : State} (hwf : c.WellFormed) (hinv : InvExceptPC base c entry .objCont σ₁ d t)
    (hk : σ₁.k = c.indices.size)
    (hpc : s.pc = base + Stage2Labels.obj_close) (hrun : s.status = .Running)
    (hsp : s.sp = t.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x2] → s.readReg64 r = t.readReg64 r)
    (hv : ∀ i : BitVec 5, s.readVReg128 i = t.readVReg128 i)
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ₁.k + 1))) :
    Run base c entry none s (LiveMemory base c entry d) := by
  unfold InvExceptPC at hinv
  have halign := hinv.sp_aligned
  have hnowrap := hwf.idx_no_wrap
  have hok := hinv.ok
  have hn := indices_size_le c
  have hroom := hok.tape_room
  have hcap := hwf.tape_has_room
  simp only [pendingWords] at hroom
  have hm : σ₁.tape.size < c.tapeCap := by omega
  have hch := hok.chain (by simp)
  have hs1 := hch.pos
  have hsl := hch.lt
  have hhi : (c.idx + BitVec.ofNat 64 (4 * c.indices.size)).ult
      (c.idx + BitVec.ofNat 64 (4 * (σ₁.k + 1))) = true := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have k : ∀ r : Reg, r ∉ [Reg.x2] →
      s.readReg64 r = (t.setPC (ctlPC base (inputOf c.input) .objCont)).readReg64 r := by
    intro r hr; rw [hregs r hr]; simp
  have h3 : s.readReg64 .x3 = _ := (k .x3 (by simp)).trans hinv.x3
  have h4 : s.readReg64 .x4 = _ := (k .x4 (by simp)).trans hinv.x4
  have h16 : s.readReg64 .x16 = _ := (k .x16 (by simp)).trans hinv.x16
  have h17 : s.readReg64 .x17 = _ := (k .x17 (by simp)).trans hinv.x17
  have h18 : s.readReg64 .x18 = _ := (k .x18 (by simp)).trans hinv.x18
  have hsp' : s.sp = entry.sp - 432#64 := by rw [hsp]; simpa using hinv.sp
  have hvr : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 → s.readVReg128 i = entry.readVReg128 i :=
    fun i h1 h2 => by rw [hv]; simpa using hinv.vregs i h1 h2
  have hg0 := stage2_fetch base stage2_decode_0xb5c
  have hg1 := stage2_fetch base stage2_decode_0xb60
  have hg2 := stage2_fetch base stage2_decode_0xb64
  have hg3 := stage2_fetch base stage2_decode_0xb68
  have hg4 := stage2_fetch base stage2_decode_0xb6c
  have hg5 := stage2_fetch base stage2_decode_0xb70
  have hg6 := stage2_fetch base stage2_decode_0xb74
  have hg7 := stage2_fetch base stage2_decode_0xb78
  have hg8 := stage2_fetch base stage2_decode_0xb7c
  have hg9 := stage2_fetch base stage2_decode_0xb80
  have hg10 := stage2_fetch base stage2_decode_0xb84
  have hg11 := stage2_fetch base stage2_decode_0xb88
  have hg12 := stage2_fetch base stage2_decode_0xb8c
  have hg13 := stage2_fetch base stage2_decode_0xb90
  have hg14 := stage2_fetch base stage2_decode_0xb94
  have hg15 := stage2_fetch base stage2_decode_0xb98
  have hf0 := stage2_fetch base stage2_decode_0xa64
  have hf1 := stage2_fetch base stage2_decode_0xa68
  have hf2 := stage2_fetch base stage2_decode_0xa6c
  have hf3 := stage2_fetch base stage2_decode_0xa70
  have hf4 := stage2_fetch base stage2_decode_0xa74
  change s.pc = base + 0xb5c#64 at hpc
  unfold Run
  rw [live_tape2_split base c entry d σ₁.scope σ₁.tape.size hsl hm]
  sym_block
  rw [live_tape2_join base c entry d σ₁.scope σ₁.tape.size hsl hm]
  exact fail_exit base c entry _ _ (by simp) (by simp [hrun]) (by simp [hsp']) halign (by simp [h18])
    (fun i h1 h2 => by simpa using hvr i h1 h2)
    ⟨hinv.sized.str, hinv.sized.low, hinv.sized.gapA, hinv.sized.gapB⟩

end SimdJson.Stage2
