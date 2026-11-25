import SimdJson.Proofs.Stage2Basic
import SimdJson.Proofs.Stage2NumberInterface
import SimdJson.Proofs.ObjCont.Decodes

/-!
# Stage 2 objects: `.Lobj_not_comma`

`cmp w10, #0x7d; b.eq .Lobj_close; b .Lfail` (`0x1864 … 0x186c`), shared by every `OBJ_CONT`
expansion: after a member value, the token is not `,`; `}` closes the object, anything else
fails.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

theorem oc_setPC_self {s : State} {pc : BitVec 64} (hpc : s.pc = pc) : s.setPC pc = s := by
  cases s; simp [State.setPC] at hpc ⊢; exact hpc.symm

/-- **`.Lobj_not_comma`**, reached from a state `s0` at `.objCont` for `σ` after `NEXT` read the
    byte `b` (`s1` differs from `s0` in `x2, x9, x10`, the flags and the pc): `}` continues at
    `.Lobj_close` for `{ σ with k := σ.k + 1 }`, anything else returns `-1`. -/
theorem oc_not_comma_spec (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data)
    (s0 s1 : State) (r : Option (Array UInt64 × Array UInt8)) (b : UInt8)
    (hinv : Inv base c entry .objCont σ d s0)
    (hpc : s1.pc = base + 0x1864#64) (hkeep : Keeps [.x2, .x9, .x10] s0 s1)
    (h2 : s1.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * (σ.k + 1)))
    (h10 : s1.readReg64 .x10 = b.toBitVec.zeroExtend 64)
    (hclose : b = 0x7d → σ.k < c.indices.size ∧
      Continues base c entry r (.next .objClose { σ with k := σ.k + 1 }))
    (hfail : b ≠ 0x7d → r = none) :
    SepWP (machineCode base) (returnAddress entry) s1 (LiveMemory base c entry d)
      (FinalPost c entry r) := by
  obtain ⟨hrun1, hsp1, hr1, hv1⟩ := hkeep
  have hok := hinv.ok
  have halign := hinv.sp_aligned
  have hf0 := stage2_fetch base oc_decode_0x1864
  have hf1 := stage2_fetch base oc_decode_0x1868
  have hf2 := stage2_fetch base oc_decode_0x186c
  have hx18 : s1.readReg64 .x18 = entry.readReg64 .x18 := (hr1 .x18 (by simp)).trans hinv.x18
  wp_step
  wp_step
  by_cases hb : b = 0x7d
  · obtain ⟨hlt, hc⟩ := hclose hb
    subst hb
    rw [if_pos (by decide)]
    have hok' : StateOk c (inputOf c.input) .objClose { σ with k := σ.k + 1 } := by
      have hroom := hok.tape_room
      have hstr := hok.str_room
      have hk1 := hok.k_pos
      simp only [pendingWords, pendingStrBytes] at hroom hstr
      have hmono := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hlt
      refine ⟨by simp, by show σ.k + 1 ≤ c.indices.size; omega,
        by simp [pendingWords]; omega, hok.tape_pos,
        hok.scope_lt, by simp; have := hok.count_le; omega, ?_, hok.bs_le,
        bs_first_of hok _ (by simp) (by simp; omega), fun p hp => by simp at hp,
        fun _ => (hok.chain (by simp)).mono_k (by simp), fun _ => hok.root_open (by simp)⟩
      simp only [pendingStrBytes, Nat.add_sub_cancel]
      omega
    refine hc .objClose { σ with k := σ.k + 1 } d _ (Reach.here _ _) ?_
    refine inv_transfer hinv hok' (by simp [ctlPC]) (by simp [hrun1]) (by simp [hsp1]) ?_
      (fun i => by simp [hv1]) ?_ ?_ (fun p hp => by simp at hp) rfl rfl rfl rfl rfl
    · intro r hr
      have hr' : r ∉ [Reg.x2, .x9, .x10] := by
        intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h <;> simp [h]
      simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState]
      exact hr1 r hr'
    · simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState, h2]
    · simp only [Arm64.State.readReg64_setPC, Arm64.State.readReg64_setPState]
      rw [hr1 .x29 (by simp), hinv.x29]
  · have hc : ¬ (BitVec.zeroExtend 32 b.toBitVec == 125#32) = true := by
      intro h; apply hb
      apply UInt8.toBitVec_inj.mp
      simp at h; bv_decide
    rw [if_neg hc]
    wp_step
    rw [hfail hb]
    exact fail_exit base c entry d _ (by simp) (by simp [hrun1]) (by simp [hsp1, hinv.sp])
      halign (by simp [hx18]) (fun i h1 h2 => by simp [hv1, hinv.vregs i h1 h2]) hinv.sized

end SimdJson.Stage2
