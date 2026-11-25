import SimdJson.Proofs.Start.Prologue
import SimdJson.Proofs.Stage2NumberInterface

/-!
# Stage 2 entry: the first `NEXT` and the root dispatch

After the prologue's `NEXT` (`0x140`) the machine is, for the model state
`st_σ1 = { initial with k := 1 }`, everything `Inv` says at `.docEnd` except the program
counter (`st_inv1`). `st_first_spec` runs `NEXT` and the three-way dispatch on the first byte
(`[` → `.Lr_lb`, `{` → `.Lr_lc`, else `.Lroot_scalar`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  firstBackslash initial)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.NeonSteps (lane8 splat8)

set_option linter.literalFetch false

/-- The model state after the first `NEXT`. -/
abbrev st_σ1 (inp : Input) : S := { initial inp with k := 1 }

/-- No backslash before the first one. -/
theorem st_fb0_min (input : ByteArray) :
    ∀ i, i < firstBackslash (inputOf input) 0 → byte (inputOf input) i ≠ 0x5c := by
  intro i hi
  cases hfind : (List.range input.size).find? (fun i => input.get! i == 0x5c) with
  | none =>
    rw [st_bs_none input hfind] at hi
    rw [List.find?_range_eq_none] at hfind
    have := hfind i hi
    rw [StringEsc.byte_inputOf input i hi] at this
    simpa using this
  | some j =>
    obtain ⟨_, _, hlt, hfb⟩ := st_bs_some input j hfind
    rw [hfb] at hi
    exact hlt i hi

theorem st_fb0_le (input : ByteArray) : firstBackslash (inputOf input) 0 ≤ input.size := by
  cases hfind : (List.range input.size).find? (fun i => input.get! i == 0x5c) with
  | none => rw [st_bs_none input hfind]; exact Nat.le_refl _
  | some j => obtain ⟨h, _, _, hfb⟩ := st_bs_some input j hfind; omega

theorem st_v25_init : ¬ ∃ i : Fin 16, (lane8 (splat8 0xff#8) i).toNat < 0x20 := by decide

theorem st_ok1 (c : Call) (hn : 0 < c.indices.size) :
    StateOk c (inputOf c.input) .docEnd (st_σ1 (inputOf c.input)) where
  k_pos := by simp
  k_le := by show 1 ≤ c.indices.size; omega
  tape_room := by simp [pendingWords, initial]
  tape_pos := by simp [initial]
  scope_lt := by simp [initial]
  count_le := by simp [initial]
  str_room := by simp [pendingStrBytes, initial]
  bs_le := st_fb0_le c.input
  bs_first := fun i _ hi => st_fb0_min c.input i hi
  value_at := fun p hp => by simp at hp
  chain := fun h => absurd rfl h
  root_open := fun h => absurd rfl h

/-- **After the first `NEXT`**: `Inv` at `.docEnd` for `st_σ1`, but for the program counter. -/
theorem st_inv1 {base : BitVec 64} {c : Call} {entry : State} {d : Data} {s0 s : State}
    (hat : st_AtNext base c entry d s0) (hrun : s.status = .Running) (hsp : s.sp = s0.sp)
    (hk : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10] → s.readReg64 r = s0.readReg64 r)
    (hv : ∀ i : BitVec 5, s.readVReg128 i = s0.readVReg128 i)
    (hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * 1)) :
    InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s := by
  unfold InvExceptPC
  have k : ∀ r : Reg, r ∉ [Reg.x2, .x9, .x10] →
      (s.setPC (ctlPC base (inputOf c.input) .docEnd)).readReg64 r = s0.readReg64 r :=
    fun r hr => by simp only [Arm64.State.readReg64_setPC]; exact hk r hr
  have kv : ∀ i : BitVec 5,
      (s.setPC (ctlPC base (inputOf c.input) .docEnd)).readVReg128 i = s0.readVReg128 i :=
    fun i => by simp only [ProofLib.State.readVReg128_setPC]; exact hv i
  exact
    { ok := st_ok1 c hat.n_pos,
      sized := hat.sized, pc := by simp, running := by simp [hrun],
      sp := by simp [hsp, hat.sp], sp_aligned := hat.sp_aligned,
      x18 := (k .x18 (by simp)).trans hat.x18,
      vregs := fun i h1 h2 => (kv i).trans (hat.vregs i h1 h2),
      x0 := (k .x0 (by simp)).trans hat.x0, x1 := (k .x1 (by simp)).trans hat.x1,
      x2 := by simp [hx2, initial],
      x3 := (k .x3 (by simp)).trans hat.x3,
      x4 := by rw [k .x4 (by simp), hat.x4]; simp [initial],
      x5 := by rw [k .x5 (by simp), hat.x5]; simp [initial],
      x6 := (k .x6 (by simp)).trans hat.x6, x7 := (k .x7 (by simp)).trans hat.x7,
      x16 := by rw [k .x16 (by simp), hat.x16]; simp [initial],
      x17 := (k .x17 (by simp)).trans hat.x17, x28 := (k .x28 (by simp)).trans hat.x28,
      x8 := by rw [k .x8 (by simp)]; exact hat.x8,
      x29 := by rw [k .x29 (by simp), hat.x29]; simp [initial],
      v25 := by
        rw [kv, hat.v25]
        simp only [initial]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd h st_v25_init,
      x9 := fun p hp => by simp at hp,
      x19 := (k .x19 (by simp)).trans hat.x19, x20 := (k .x20 (by simp)).trans hat.x20,
      x21 := (k .x21 (by simp)).trans hat.x21, x22 := (k .x22 (by simp)).trans hat.x22,
      x23 := (k .x23 (by simp)).trans hat.x23, x24 := (k .x24 (by simp)).trans hat.x24,
      x25 := (k .x25 (by simp)).trans hat.x25, x26 := (k .x26 (by simp)).trans hat.x26,
      x27 := (k .x27 (by simp)).trans hat.x27,
      v16 := (kv _).trans hat.v16, v17 := (kv _).trans hat.v17, v18 := (kv _).trans hat.v18,
      v19 := (kv _).trans hat.v19, v20 := (kv _).trans hat.v20, v21 := (kv _).trans hat.v21,
      v22 := (kv _).trans hat.v22, v23 := (kv _).trans hat.v23, v24 := (kv _).trans hat.v24,
      tape := fun i hi h1 => by simp [initial] at hi; omega,
      str := fun i hi => by simp [initial] at hi }

/-- `InvExceptPC` at `.docEnd` survives anything that writes only temporaries and flags. -/
theorem st_invx_move {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s s' : State} (hinv : InvExceptPC base c entry .docEnd σ d s)
    (hrun' : s'.status = .Running) (hsp' : s'.sp = s.sp)
    (hregs : ∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15] →
      s'.readReg64 r = s.readReg64 r)
    (hv : ∀ i : BitVec 5, s'.readVReg128 i = s.readVReg128 i) :
    InvExceptPC base c entry .docEnd σ d s' := by
  unfold InvExceptPC at hinv ⊢
  refine inv_transfer hinv hinv.ok (by simp) (by simp [hrun']) (by simp [hsp']) ?_
    (fun i => by simp [hv]) ?_ ?_ (fun p hp => by simp at hp) rfl rfl rfl rfl rfl
  · intro r hr
    simp only [Arm64.State.readReg64_setPC]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact hregs r (by simp [hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1])
  · simp only [Arm64.State.readReg64_setPC]
    rw [hregs .x2 (by simp)]
    have := hinv.x2; simpa using this
  · simp only [Arm64.State.readReg64_setPC]
    rw [hregs .x29 (by simp)]
    have := hinv.x29; simpa using this

theorem st_idx0 (c : Call) (hwf : c.WellFormed) (hn : 0 < c.indices.size) :
    (idxFinal c 0).toNat = c.indices[0] := by
  rw [idxFinal_toNat c hwf 0 hn]
  simp only [hn, ite_true, Array.getD, dif_pos hn]
  rfl

/-- **The first `NEXT` and the root dispatch** (`0x140` → `0x158`). -/
theorem st_first_spec {post : State → SepProp → Prop} (base : BitVec 64) (c : Call)
    (entry : State) (d : Data) (s0 : State) (hwf : c.WellFormed) (hat : st_AtNext base c entry d s0)
    (hArr : ∀ s : State, s.pc = base + Stage2Labels.r_lb →
      InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s →
      byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) = 0x5b →
      SepWP (machineCode base) (returnAddress entry) s (LiveMemory base c entry d) post)
    (hObj : ∀ s : State, s.pc = base + Stage2Labels.r_lc →
      InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s →
      byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) = 0x7b →
      SepWP (machineCode base) (returnAddress entry) s (LiveMemory base c entry d) post)
    (hSc : ∀ s : State, s.pc = base + Stage2Labels.root_scalar →
      InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s →
      s.readReg64 .x9 = BitVec.ofNat 64 ((inputOf c.input).idx.getD 0 0) →
      s.readReg64 .x10 = (byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0)).toBitVec.zeroExtend 64 →
      byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) ≠ 0x5b →
      byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) ≠ 0x7b →
      SepWP (machineCode base) (returnAddress entry) s (LiveMemory base c entry d) post) :
    SepWP (machineCode base) (returnAddress entry) s0 (LiveMemory base c entry d) post := by
  have hn0 := hat.n_pos
  have hf0 := stage2_fetch base st_decode_0x140
  have hf1 := stage2_fetch base st_decode_0x144
  have hf2 := stage2_fetch base st_decode_0x148
  have hf3 := stage2_fetch base st_decode_0x14c
  have hf4 := stage2_fetch base st_decode_0x150
  have hf5 := stage2_fetch base st_decode_0x154
  have hf6 := stage2_fetch base st_decode_0x158
  have hp : (idxFinal c 0).toNat < c.input.size := by
    rw [st_idx0 c hwf hn0]; exact (index_facts c.input).2 0 hn0
  refine next_spec base c entry d s0 0x140#64 0 hat.pc hat.running hf0 hf1
    (by rw [hat.x2]; simp) (by omega) hat.x0 hp ?_
  intro s1 hpc1 hkeep h2 h9 h10
  obtain ⟨hrun1, hsp1, hr1, hv1⟩ := hkeep
  rw [st_idx0 c hwf hn0, ← idx_getD_eq c hn0] at h9 h10
  simp only [BitVec.reduceAdd] at hpc1
  have hinv1 := st_inv1 hat hrun1 hsp1 hr1 hv1 (by rw [h2])
  generalize hB : byte (inputOf c.input) ((inputOf c.input).idx.getD 0 0) = b at *
  wp_step
  wp_step
  have hmv : ∀ (s' : State), s'.status = .Running → s'.sp = s1.sp →
      (∀ r : Reg, r ∉ [Reg.x9, .x10, .x11, .x12, .x13, .x14, .x15] →
        s'.readReg64 r = s1.readReg64 r) →
      (∀ i : BitVec 5, s'.readVReg128 i = s1.readVReg128 i) →
      InvExceptPC base c entry .docEnd (st_σ1 (inputOf c.input)) d s' :=
    fun s' h1 h2 h3 h4 => st_invx_move hinv1 h1 h2 h3 h4
  by_cases hb1 : b = 0x5b
  · rw [if_pos (by rw [hb1]; decide)]
    refine hArr _ (by simp) ?_ hb1
    exact hmv _ (by simp [hrun1]) (by simp) (fun r _ => by simp) (fun i => by simp)
  have hc_hb1 : ¬ ((BitVec.zeroExtend 32 b.toBitVec == 91#32) = true) := by
    intro h; apply hb1; simp only [beq_iff_eq] at h
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp at this; simpa using this
  rw [if_neg hc_hb1]
  wp_step
  wp_step
  by_cases hb2 : b = 0x7b
  · rw [if_pos (by rw [hb2]; decide)]
    refine hObj _ (by simp) ?_ hb2
    exact hmv _ (by simp [hrun1]) (by simp) (fun r _ => by simp) (fun i => by simp)
  have hc_hb2 : ¬ ((BitVec.zeroExtend 32 b.toBitVec == 123#32) = true) := by
    intro h; apply hb2; simp only [beq_iff_eq] at h
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp at this; simpa using this
  rw [if_neg hc_hb2]
  wp_step
  refine hSc _ (by simp) ?_ (by simp [h9]) (by simp [h10]) hb1 hb2
  exact hmv _ (by simp [hrun1]) (by simp) (fun r _ => by simp) (fun i => by simp)

end SimdJson.Stage2
