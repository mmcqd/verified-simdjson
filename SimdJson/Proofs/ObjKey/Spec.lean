import SimdJson.Proofs.ObjKey.Slow

/-!
# Stage 2 objects: `OBJ_KEY` at any site

`obj_key_spec`: the macro `OBJ_KEY slow, back` (`STRING slow; back: NEXT; cmp w10, #0x3a;
b.ne .Lfail; NEXT; cmp w10, #0x22; b.eq .Lo_str; DISPATCH_OBJ`) with its `KEY_STUB`
(`slow: bl .Lstring_slow; b back`) performs the model's `key`: it ends at the member value's
handler with `Inv` there, or at `.Lfail` when `key` fails.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (Input S Ctl Outcome Result Reach inputOf step start byte index_facts
  stringAt)
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

set_option maxHeartbeats 1000000 in
/-- **`OBJ_KEY` with its `KEY_STUB`** at the site `base + k` (stub at `base + ks`, `back` at
    `base + kb = base + (k + 92)`), entered with `w9 = p` the key's opening quote (the index
    entry before the cursor) and the frame of `Inv` for `σ`: the function finishes with the
    model's result, provided every control point the model's `key` reaches does. -/
theorem obj_key_spec (hSlow : StringSlowStatement)
    (base : BitVec 64) (c : Call) (entry : State) (σ : S) (d : Data) (s : State)
    (r : Option (Array UInt64 × Array UInt8)) (p : Nat)
    (k ks kb o1 o2 o3 o4 o5 o6 : BitVec 64)
    (hwf : c.WellFormed) (hpc : s.pc = base + k) (hrun : s.status = .Running)
    -- `STRING`: the routing prefix
    (hf0 : (machineCode base).fetch (base + k) =
      some (.ldr .W32 .W32 false (.gpr 11#5) (.PostIndex (.gpr 2#5) 4#64)))
    (hf1 : (machineCode base).fetch (base + (k + 4#64)) =
      some (.addSubShift .W64 .SUBS .xzr (.gpr 11#5) (.gpr 8#5) .LSL 0))
    (hf2 : (machineCode base).fetch (base + (k + 8#64)) = some (.bCond .HI o1))
    (hf3 : (machineCode base).fetch (base + (k + 12#64)) =
      some (.addSubShift .W32 .SUB (.gpr 15#5) (.gpr 11#5) (.gpr 9#5) .LSL 0))
    (hf4 : (machineCode base).fetch (base + (k + 16#64)) =
      some (.addSubImm .W32 .SUB (.gpr 12#5) (.gpr 15#5) 1#12 false))
    (hf5 : (machineCode base).fetch (base + (k + 20#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 12#5) 32#12 false))
    (hf6 : (machineCode base).fetch (base + (k + 24#64)) = some (.bCond .HI o2))
    (hsl1 : base + (k + 8#64) + o1 = base + ks) (hsl2 : base + (k + 24#64) + o2 = base + ks)
    -- `STRING`: the inline copy
    (hg0 : (machineCode base).fetch (base + (k + 28#64)) =
      some (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 0#5) (.gpr 9#5) .LSL 0))
    (hg1 : (machineCode base).fetch (base + (k + 32#64)) =
      some (.addSubImm .W64 .ADD (.gpr 13#5) (.gpr 13#5) 1#12 false))
    (hg2 : (machineCode base).fetch (base + (k + 36#64)) =
      some (.ldpSimd .Q128 0#5 1#5 (.Offset (.gpr 13#5) 0#64)))
    (hg3 : (machineCode base).fetch (base + (k + 40#64)) =
      some (.addSubExt .W64 .SUB (.gpr 10#5) .sp (.gpr 12#5) .UXTX 0))
    (hg4 : (machineCode base).fetch (base + (k + 44#64)) =
      some (.ldpSimd .Q128 2#5 3#5 (.Offset (.gpr 10#5) 400#64)))
    (hg5 : (machineCode base).fetch (base + (k + 48#64)) =
      some (.simdThreeSame true false 2#2 2#5 3#5 0#5 2#5))
    (hg6 : (machineCode base).fetch (base + (k + 52#64)) =
      some (.simdThreeSame true false 2#2 3#5 3#5 1#5 3#5))
    (hg7 : (machineCode base).fetch (base + (k + 56#64)) =
      some (.simdThreeSame true true 0#2 3#5 13#5 2#5 2#5))
    (hg8 : (machineCode base).fetch (base + (k + 60#64)) =
      some (.simdThreeSame true true 0#2 2#5 13#5 25#5 25#5))
    (hg9 : (machineCode base).fetch (base + (k + 64#64)) =
      some (.addSubShift .W64 .SUB (.gpr 14#5) (.gpr 5#5) (.gpr 28#5) .LSL 0))
    (hg10 : (machineCode base).fetch (base + (k + 68#64)) =
      some (.logicalShift .W64 .ORR (.gpr 14#5) (.gpr 14#5) (.gpr 19#5) .LSL 0))
    (hg11 : (machineCode base).fetch (base + (k + 72#64)) =
      some (.str .X64 (.gpr 14#5) (.PostIndex (.gpr 4#5) 8#64)))
    (hg12 : (machineCode base).fetch (base + (k + 76#64)) =
      some (.str .W32 (.gpr 12#5) (.PostIndex (.gpr 5#5) 4#64)))
    (hg13 : (machineCode base).fetch (base + (k + 80#64)) =
      some (.stpSimd .Q128 0#5 1#5 (.Offset (.gpr 5#5) 0#64)))
    (hg14 : (machineCode base).fetch (base + (k + 84#64)) =
      some (.str .B8 .xzr (.RegOffset (.gpr 5#5) (.gpr 12#5) .UXTX 0)))
    (hg15 : (machineCode base).fetch (base + (k + 88#64)) =
      some (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 5#5) (.gpr 15#5) .LSL 0))
    -- `back:` the rest of `OBJ_KEY`
    (hkb : k + 92#64 = kb)
    (ht0 : (machineCode base).fetch (base + kb) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 4#64)))
    (ht1 : (machineCode base).fetch (base + (kb + 4#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (ht2 : (machineCode base).fetch (base + (kb + 8#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 58#12 false))
    (ht3 : (machineCode base).fetch (base + (kb + 12#64)) = some (.bCond .NE o3))
    (ht4 : (machineCode base).fetch (base + (kb + 16#64)) =
      some (.ldr .W32 .W32 false (.gpr 9#5) (.PostIndex (.gpr 2#5) 4#64)))
    (ht5 : (machineCode base).fetch (base + (kb + 20#64)) =
      some (.ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 0#5) (.gpr 9#5) .UXTX 0)))
    (ht6 : (machineCode base).fetch (base + (kb + 24#64)) =
      some (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 34#12 false))
    (ht7 : (machineCode base).fetch (base + (kb + 28#64)) = some (.bCond .EQ o4))
    (ht8 : (machineCode base).fetch (base + (kb + 32#64)) =
      some (.ldr .W32 .B8 false (.gpr 11#5) (.RegOffset (.gpr 7#5) (.gpr 10#5) .UXTX 0)))
    (ht9 : (machineCode base).fetch (base + (kb + 36#64)) =
      some (.ldr .W64 .X64 false (.gpr 12#5) (.RegOffset (.gpr 24#5) (.gpr 11#5) .UXTX 3)))
    (ht10 : (machineCode base).fetch (base + (kb + 40#64)) = some (.br (.gpr 12#5)))
    (ho3 : base + (kb + 12#64) + o3 = base + Stage2Labels.fail)
    (ho4 : base + (kb + 28#64) + o4 = base + Stage2Labels.o_str)
    -- `KEY_STUB`
    (hs0 : (machineCode base).fetch (base + ks) = some (.bl o5))
    (hs1 : (machineCode base).fetch (base + ks + 4#64) = some (.b o6))
    (ho5 : base + ks + o5 = base + Stage2Labels.string_slow)
    (ho6 : base + ks + 4#64 + o6 = base + kb)
    -- the state
    (hinv : InvExceptPC base c entry .objCont σ d s)
    (hp : (inputOf c.input).idx.getD (σ.k - 1) 0 = p) (hq : byte (inputOf c.input) p = 0x22)
    (hx9 : s.readReg64 .x9 = BitVec.ofNat 64 p)
    (hroom : σ.str.size + 3 ≤ 3 * (p + 1))
    (hres : Result (inputOf c.input) (SimdJson.Model.Stage2.key (inputOf c.input) σ p) r)
    (hcont : Continues base c entry r (SimdJson.Model.Stage2.key (inputOf c.input) σ p)) :
    Run base c entry r s (LiveMemory base c entry d) := by
  have hac : AfterScalar .objCont := Or.inr (Or.inl rfl)
  have hok := hinv.ok
  have hx2 : s.readReg64 .x2 = c.idx + BitVec.ofNat 64 (4 * σ.k) := by
    have := hinv.x2; simpa using this
  have hn := indices_size_le c
  have hsz := hwf.size_lt_2GiB
  have hk1 : 1 ≤ σ.k := hok.k_pos
  have hkn : σ.k ≤ c.indices.size := hok.k_le
  have hn0 : 0 < c.indices.size := by omega
  have hp' : c.indices[σ.k - 1] = p := by rw [← hp, idx_getD_eq c (by omega)]
  have hpl : p < c.input.size := by rw [← hp']; exact (index_facts c.input).2 _ _
  -- after the key string, from `back`
  have htail : ∀ (σ' : S) (d' : Data) (s' : State), stringAt (inputOf c.input) σ p = some σ' →
      InvExceptPC base c entry .objCont σ' d' s' → s'.pc = base + kb →
      Run base c entry r s' (LiveMemory base c entry d') := by
    intro σ' d' s' hst hinv' hpc'
    rw [ok_key_eq, hst] at hres hcont
    have hrun' : s'.status = .Running := by have := hinv'.running; simpa using this
    exact ok_key_tail_spec base c entry σ' d' s' r kb o3 o4 hwf hpc' hrun' ht0 ht1 ht2 ht3 ht4 ht5
      ht6 ht7 ht8 ht9 ht10 ho3 ho4 hinv' hres hcont
  unfold Run
  refine string_prefix_spec base c entry d s k o1 o2 (base + ks) σ.k p hpc hrun hf0 hf1 hf2 hf3
    hf4 hf5 hf6 hsl1 hsl2 hx2 (by omega) hx9 (by omega) ?_ ?_
  · -- the slow path: `KEY_STUB`
    intro s' hpc' hkeep h2' h11' h12'
    have hkeep' := hkeep
    obtain ⟨hrun', hsp', hr', hv'⟩ := hkeep
    refine ok_key_slow_site hSlow base c entry σ d s' r p (base + ks) o5 o6 (base + kb) hwf hpc' hrun'
      hs0 hs1 ho5 ho6 (ok_inv_except_restore hac hinv hkeep' hx2) h2' hp hq
      (by rw [hr' .x9 (by simp)]; exact hx9) h11' ?_ hroom ?_
    · intro hk hle
      rw [hr' .x8 (by simp)] at hle
      have hq' : (idxFinal c σ.k).toNat = c.indices[σ.k] := by
        rw [idxFinal_toNat c hwf σ.k hn0]
        simp only [hk, ite_true, Array.getD, dif_pos hk]
        rfl
      have hpq : p < c.indices[σ.k] := by
        have := idx_getD_lt c (a := σ.k - 1) (b := σ.k) (by omega) hk
        rw [idx_getD_eq c (by omega), idx_getD_eq c hk, hp'] at this
        exact this
      have hqs : c.indices[σ.k] < c.input.size := (index_facts c.input).2 _ _
      have h := h12' hle
      rw [hq'] at h ⊢
      have e : (c.indices[σ.k] + 2 ^ 32 - p - 1) % 2 ^ 32 = c.indices[σ.k] - p - 1 := by omega
      rw [e] at h
      exact h
    · split
      · rename_i σ' hσ
        intro d' s'' hinv'' hpc''
        exact htail σ' d' s'' hσ hinv'' hpc''
      · rename_i hσ
        rw [ok_key_eq, hσ] at hres
        exact result_fail hres
  · -- the fast path: the inline copy
    intro s' hpc' hkeep h2' h11' hle hlen h12' h15'
    have hkeep' := hkeep
    obtain ⟨hrun', hsp', hr', hv'⟩ := hkeep
    refine string_inline_spec base c entry .objCont σ d s' k p hwf hac hpc' hrun' hg0 hg1 hg2 hg3
      hg4 hg5 hg6 hg7 hg8 hg9 hg10 hg11 hg12 hg13 hg14 hg15
      (ok_inv_except_restore hac hinv hkeep' hx2) h2' hp (by rw [hr' .x9 (by simp)]; exact hx9)
      (by rw [hr' .x8 (by simp)]; exact hle) hlen h12' h15' hroom ?_
    intro σ' d' s'' hst hinv'' hpc''
    rw [hkb] at hpc''
    exact htail σ' d' s'' hst hinv'' hpc''

end SimdJson.Stage2
