import SimdJson.Proofs.ObjNum.ElParts

/-!
# Numbers in objects: the three inline conversions of `.Lo_num`

* `on_el21` (`21:` `0x1110`, the byte after the number is `,`): zero label `240:` (`0x13a0`),
  slow label `24:` (`0x13ac`), both `b 27b`; `27:` (`0x1188`) is `OBJ_COMMA_KEY`;
* `on_el22` (`22:` `0x13b8`, `}`): `250:` (`0x1438`), `25:` (`0x1444`), both `b 28b`;
  `28:` (`0x1430`) is `add x2, x2, #4; b .Lobj_close`;
* `on_el23` (`23:` `0x1450`, another terminator): `260:` (`0x14cc`), `26:` (`0x14d8`), and the
  fall-through (`0x14c8`), each `b .Lobject_continue`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step byte pushNumber
  numberWords numberValue fastNumber fastScan FastScan isTerminator signBit elFast elSlow
  elInline)
open SimdJson.Stage2.NumMant (numRd negBit)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 1000000 in
/-- **`0x1110`: the inline conversion** followed by `,`. -/
theorem on_el21 (hSlow : StringSlowStatement) (hEl : ElRoutineStatement) {base : BitVec 64}
    {c : Call} {entry : State} {p : Nat} {σ : S} {r : Option (Array UInt64 × Array UInt8)}
    {d : Data} (hS : OnSetup base c entry p σ r) :
    OnEl base c entry p σ r d 0x1110#64 (· = 0x2c) := by
  intro s sig e q hpc hrun hinv hx9 hx11 hx14 hx13 he1 he2 hscan hq
  have hok := on_scan_ok c p hS.hp
  rw [hscan] at hok
  obtain ⟨-, -, hsig, -⟩ := hok
  have hfin : OnFinAt base c entry p σ r q 0x1188#64 := fun dn d' t hf hinvt hpct =>
    on_fin_comma hS hf hq (on_comma_27 hSlow base c entry _ _ hS.wf) hinvt hpct
  have hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    have := hinv.x4; simpa [InvExceptPC] using this
  have hx26 : s.readReg64 .x26 = 0x6400000000000000#64 := by
    have := hinv.x26; simpa [InvExceptPC] using this
  have hx27 : s.readReg64 .x27 = c.tables + 1952#64 := by
    have := hinv.x27; simpa [InvExceptPC] using this
  have hm : σ.tape.size + 1 < c.tapeCap := by
    have := hS.room; have := hS.kn; have := hS.wf.tape_has_room; omega
  unfold Run
  refine el_inline_obj21 base c entry d s sig e (numRd c p == 0x2d) σ.tape.size hpc hrun hx14 hsig
    hx13 he1 he2 (by rw [hx11]; rfl) hx27 hx26 hx4 hm ?_ ?_ ?_
  · intro h0
    exact on_el_zero 0x13a0#64 hS hinv hx11 hscan h0 (stage2_fetch base onum_decode_0x13a0)
      (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x13a4)
      (on_finat_b (k := 0x13a0#64 + 8#64) (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x13a8)
        (by bv_omega) hfin)
  · intro hpos hnone
    exact on_el_slow hEl 0x13ac#64 _ hS hinv hx9 hx11 hx14 hx13 he1 he2 hsig hscan hpos hnone
      (stage2_fetch base onum_decode_0x13ac)
      (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x13b0) (by bv_omega)
      (on_finat_b (k := 0x13ac#64 + 8#64) (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x13b4)
        (by bv_omega) hfin)
  · intro hpos bits hin
    exact on_el_done 0x1188#64 hS hinv hscan hpos bits hin hfin


set_option maxHeartbeats 1000000 in
/-- **`0x13b8`: the inline conversion** followed by `}`. -/
theorem on_el22 (hSlow : StringSlowStatement) (hEl : ElRoutineStatement) {base : BitVec 64}
    {c : Call} {entry : State} {p : Nat} {σ : S} {r : Option (Array UInt64 × Array UInt8)}
    {d : Data} (hS : OnSetup base c entry p σ r) :
    OnEl base c entry p σ r d 0x13b8#64 (· = 0x7d) := by
  intro s sig e q hpc hrun hinv hx9 hx11 hx14 hx13 he1 he2 hscan hq
  have hok := on_scan_ok c p hS.hp
  rw [hscan] at hok
  obtain ⟨-, -, hsig, -⟩ := hok
  have hfin : OnFinAt base c entry p σ r q 0x1430#64 := fun dn d' t hf hinvt hpct =>
    on_fin_close hS hf hq hinvt hpct (stage2_fetch base onum_decode_0x1430)
      (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x1434) (by bv_omega)
  have hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    have := hinv.x4; simpa [InvExceptPC] using this
  have hx26 : s.readReg64 .x26 = 0x6400000000000000#64 := by
    have := hinv.x26; simpa [InvExceptPC] using this
  have hx27 : s.readReg64 .x27 = c.tables + 1952#64 := by
    have := hinv.x27; simpa [InvExceptPC] using this
  have hm : σ.tape.size + 1 < c.tapeCap := by
    have := hS.room; have := hS.kn; have := hS.wf.tape_has_room; omega
  unfold Run
  refine el_inline_obj22 base c entry d s sig e (numRd c p == 0x2d) σ.tape.size hpc hrun hx14 hsig
    hx13 he1 he2 (by rw [hx11]; rfl) hx27 hx26 hx4 hm ?_ ?_ ?_
  · intro h0
    exact on_el_zero 0x1438#64 hS hinv hx11 hscan h0 (stage2_fetch base onum_decode_0x1438)
      (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x143c)
      (on_finat_b (k := 0x1438#64 + 8#64) (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x1440)
        (by bv_omega) hfin)
  · intro hpos hnone
    exact on_el_slow hEl 0x1444#64 _ hS hinv hx9 hx11 hx14 hx13 he1 he2 hsig hscan hpos hnone
      (stage2_fetch base onum_decode_0x1444)
      (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x1448) (by bv_omega)
      (on_finat_b (k := 0x1444#64 + 8#64) (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x144c)
        (by bv_omega) hfin)
  · intro hpos bits hin
    exact on_el_done 0x1430#64 hS hinv hscan hpos bits hin hfin


set_option maxHeartbeats 1000000 in
/-- **`0x1450`: the inline conversion** followed by another terminator. -/
theorem on_el23 (hSlow : StringSlowStatement) (hEl : ElRoutineStatement) {base : BitVec 64}
    {c : Call} {entry : State} {p : Nat} {σ : S} {r : Option (Array UInt64 × Array UInt8)}
    {d : Data} (hS : OnSetup base c entry p σ r) :
    OnEl base c entry p σ r d 0x1450#64 fun b => isTerminator b = true := by
  intro s sig e q hpc hrun hinv hx9 hx11 hx14 hx13 he1 he2 hscan hq
  have hok := on_scan_ok c p hS.hp
  rw [hscan] at hok
  obtain ⟨-, -, hsig, -⟩ := hok
  have hcat : ∀ {k o : BitVec 64}, (machineCode base).fetch (base + k) = some (.b o) →
      base + k + o = base + Stage2Labels.object_continue → OnFinAt base c entry p σ r q k :=
    fun hfe ho dn d' t hf hinvt hpct => on_fin_cont hS hf hinvt hpct hfe ho
  have hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * σ.tape.size) := by
    have := hinv.x4; simpa [InvExceptPC] using this
  have hx26 : s.readReg64 .x26 = 0x6400000000000000#64 := by
    have := hinv.x26; simpa [InvExceptPC] using this
  have hx27 : s.readReg64 .x27 = c.tables + 1952#64 := by
    have := hinv.x27; simpa [InvExceptPC] using this
  have hm : σ.tape.size + 1 < c.tapeCap := by
    have := hS.room; have := hS.kn; have := hS.wf.tape_has_room; omega
  unfold Run
  refine el_inline_obj23 base c entry d s sig e (numRd c p == 0x2d) σ.tape.size hpc hrun hx14 hsig
    hx13 he1 he2 (by rw [hx11]; rfl) hx27 hx26 hx4 hm ?_ ?_ ?_
  · intro h0
    exact on_el_zero 0x14cc#64 hS hinv hx11 hscan h0 (stage2_fetch base onum_decode_0x14cc)
      (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x14d0)
      (hcat (k := 0x14cc#64 + 8#64) (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x14d4)
        (by bv_omega))
  · intro hpos hnone
    exact on_el_slow hEl 0x14d8#64 _ hS hinv hx9 hx11 hx14 hx13 he1 he2 hsig hscan hpos hnone
      (stage2_fetch base onum_decode_0x14d8)
      (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x14dc) (by bv_omega)
      (hcat (k := 0x14d8#64 + 8#64) (by simp only [BitVec.reduceAdd]; exact stage2_fetch base onum_decode_0x14e0)
        (by bv_omega))
  · intro hpos bits hin
    exact on_el_done 0x14c8#64 hS hinv hscan hpos bits hin
      (hcat (stage2_fetch base onum_decode_0x14c8) (by bv_omega))

end SimdJson.Stage2
