import SimdJson.Proofs.ObjLit.Decodes

/-!
# Stage 2 objects: `.Lobject_continue` with every index entry consumed fails

`obj_cont_limit`: the `NEXT` of `OBJ_CONT` reads a sentinel, whose byte (`[` or `{`,
`StateOk.root_open`) is not `,` (so `.Lobj_not_comma`) and not `}` (so `.Lfail`).
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

/-- **`.Lobject_continue` with every index entry consumed fails.** -/
theorem obj_cont_limit {base : BitVec 64} {c : Call} {entry : State} {σ : S} {d : Data}
    {s : State} (hwf : c.WellFormed) (hinv : Inv base c entry .objCont σ d s)
    (hk : σ.k = c.indices.size) :
    Run base c entry none s (LiveMemory base c entry d) := by
  have hok := hinv.ok
  have hn := indices_size_le c
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hn0 : 0 < c.indices.size := by omega
  have hroot := hok.root_open (by simp)
  rw [idx_getD_eq c hn0] at hroot
  have hpk : (idxFinal c σ.k).toNat = c.indices[0] := by
    rw [idxFinal_toNat c hwf σ.k hn0]
    simp only [show ¬ σ.k < c.indices.size by omega, ite_false, Array.getD, dif_pos hn0]
    rfl
  have hp : (idxFinal c σ.k).toNat < c.input.size := by
    rw [hpk]; exact (index_facts c.input).2 0 hn0
  have hpc : s.pc = base + 0x17b0#64 := hinv.pc
  have hrun := hinv.running
  have hsp := hinv.sp
  have hf0 := stage2_fetch base olit_decode_0x17b0
  have hf1 := stage2_fetch base olit_decode_0x17b4
  have hf2 := stage2_fetch base olit_decode_0x17b8
  have hf3 := stage2_fetch base olit_decode_0x17bc
  have hf4 := stage2_fetch base olit_decode_0x1864
  have hf5 := stage2_fetch base olit_decode_0x1868
  have hf6 := stage2_fetch base olit_decode_0x186c
  unfold Run
  refine next_spec base c entry d s 0x17b0#64 σ.k hpc hrun hf0 hf1 hinv.x2 (by omega) hinv.x0 hp ?_
  intro s1 hpc1 hkeep1 h2 h9 h10
  obtain ⟨hrun1, hsp1, hr1, hv1⟩ := hkeep1
  simp only [BitVec.reduceAdd] at hpc1
  rw [hpk] at h10
  rcases hroot with hb | hb <;> rw [hb] at h10
  all_goals
    wp_step
    wp_step
    wp_step
    wp_step
    wp_step
    exact fail_exit base c entry d _ (by simp) (by simp [hrun1]) (by simp [hsp1, hsp])
      hinv.sp_aligned (by regs_simp [hr1 .x18 (by simp), hinv.x18])
      (fun i h1 h2 => by simp [hv1, hinv.vregs i h1 h2]) hinv.sized

end SimdJson.Stage2
