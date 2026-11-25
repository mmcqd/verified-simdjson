import SimdJson.Proofs.Stage2Basic

/-!
# Number tails: the `fast_pow5` table and the memory steps of `EISEL_LEMIRE_Q48`

`fast_pow5[q]` (`-48 ≤ q ≤ 47`) is the 16-byte entry at table offset `1952 + 16 q`: first word
`(fastPow5 q).1` (the top 64 bits of the normalised `5^q`), second word `(fastPow5 q).2` (the
biased binary exponent base). `ldp x15, x12, [x12]` at `x27 + (q <<< 4)` reads those two words.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Format.Stage2Tables (fastPow5 byteAt tableBytes pairByte wordByte)

theorem nt_wordByte_bv (w k : Nat) (hk : k < 8) :
    BitVec.ofNat 8 (wordByte w k) = (BitVec.ofNat 64 w).extractLsb' (8 * k) 8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, wordByte, Nat.shiftRight_eq_div_pow]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk' with h | h | h | h | h | h | h | h <;> subst h <;> simp <;> omega

theorem nt_pack64_extract (x : BitVec 64) :
    pack64 (x.extractLsb' 0 8) (x.extractLsb' 8 8) (x.extractLsb' 16 8) (x.extractLsb' 24 8)
      (x.extractLsb' 32 8) (x.extractLsb' 40 8) (x.extractLsb' 48 8) (x.extractLsb' 56 8) = x := by
  unfold pack64; bv_decide

/-- The table byte at `1184 + 16 n + j` (`n < 96`, `j < 16`). -/
theorem nt_byteAt_fastPow5 (n j : Nat) (hn : n < 96) (hj : j < 16) :
    byteAt (1184 + 16 * n + j) =
      pairByte (fastPow5 ((n : Int) - 48)).1 (fastPow5 ((n : Int) - 48)).2 j := by
  unfold byteAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have h1 : (1184 + 16 * n + j - 1184) / 16 = n := by omega
  have h2 : (1184 + 16 * n + j - 1184) % 16 = j := by omega
  simp only [h1, h2]

theorem nt_tableBytes_getD (i : Nat) (hi : i < Stage2Tables.size) :
    (tableBytes.map UInt8.toBitVec).getD i 0#8 = BitVec.ofNat 8 (byteAt i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, tableBytes, List.getElem?_map,
    List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some]
  rfl

/-- The word `w` stored little-endian at table offset `off`. -/
theorem nt_load_table_word (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off w : Nat)
    (hoff : off + 8 ≤ Stage2Tables.size)
    (hb : ∀ k, k < 8 → byteAt (off + k) = wordByte w k) :
    SepLoad64 (c.tables + BitVec.ofNat 64 off) (LiveMemory base c entry d) (BitVec.ofNat 64 w) := by
  unfold LiveMemory ReadOnlyMemory
  refine SepLoad64.left (SepLoad64.right (SepLoad64.right (SepLoad64.right ?_)))
  have h := SepLoad64.of_pointsToBytesRO (a := c.tables + BitVec.ofNat 64 off)
    (P := (c.tables ↦ᵣ Stage2Tables.tableBytes.map UInt8.toBitVec) ∗ emp) (F := emp)
    (off := off) rfl (by simp [Stage2Tables.tableBytes]; omega) rfl
  rw [sepConj_emp] at h
  rw [nt_tableBytes_getD _ (by omega), nt_tableBytes_getD _ (by omega),
    nt_tableBytes_getD _ (by omega), nt_tableBytes_getD _ (by omega),
    nt_tableBytes_getD _ (by omega), nt_tableBytes_getD _ (by omega),
    nt_tableBytes_getD _ (by omega), nt_tableBytes_getD _ (by omega)] at h
  have e0 := hb 0 (by omega)
  rw [Nat.add_zero] at e0
  rw [e0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega),
    hb 6 (by omega), hb 7 (by omega), nt_wordByte_bv _ 0 (by omega), nt_wordByte_bv _ 1 (by omega),
    nt_wordByte_bv _ 2 (by omega), nt_wordByte_bv _ 3 (by omega), nt_wordByte_bv _ 4 (by omega),
    nt_wordByte_bv _ 5 (by omega), nt_wordByte_bv _ 6 (by omega), nt_wordByte_bv _ 7 (by omega)] at h
  rw [nt_pack64_extract] at h
  exact h

/-- The address `add x12, x27, x13, lsl #4` computes for `x27 = tables + 1952`, `x13 = q`. -/
theorem fastPow5_addr (t : BitVec 64) (q : Int) (h1 : -48 ≤ q) (h2 : q ≤ 47) :
    t + 1952#64 + (BitVec.ofInt 64 q <<< 4) =
      t + BitVec.ofNat 64 (1184 + 16 * (q + 48).toNat) := by
  rw [BitVec.add_assoc]; congr 1
  obtain ⟨n, hn⟩ : ∃ n : Nat, q = (n : Int) - 48 := ⟨(q + 48).toNat, by omega⟩
  subst hn
  have hn' : ((n : Int) - 48 + 48).toNat = n := by omega
  rw [hn']
  have hq : BitVec.ofInt 64 ((n : Int) - 48) = BitVec.ofNat 64 n - 48#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofInt]; simp; omega
  rw [hq]
  bv_omega

/-- **The first word of `fast_pow5[q]`**: `T = (fastPow5 q).1`. -/
theorem load_fastPow5_t (base : BitVec 64) (c : Call) (entry : State) (d : Data) (q : Int)
    (h1 : -48 ≤ q) (h2 : q ≤ 47) :
    SepLoad64 (c.tables + 1952#64 + (BitVec.ofInt 64 q <<< 4)) (LiveMemory base c entry d)
      (BitVec.ofNat 64 (fastPow5 q).1) := by
  rw [fastPow5_addr _ q h1 h2]
  have hq : q = (((q + 48).toNat : Nat) : Int) - 48 := by omega
  refine nt_load_table_word base c entry d _ _ (by simp [Stage2Tables.size]; omega) ?_
  intro k hk
  rw [nt_byteAt_fastPow5 _ k (by omega) (by omega), ← hq]
  unfold pairByte; simp only [hk, if_true]

/-- **The second word of `fast_pow5[q]`**: the exponent base `(fastPow5 q).2`. -/
theorem load_fastPow5_be (base : BitVec 64) (c : Call) (entry : State) (d : Data) (q : Int)
    (h1 : -48 ≤ q) (h2 : q ≤ 47) :
    SepLoad64 (c.tables + 1952#64 + (BitVec.ofInt 64 q <<< 4) + 8#64) (LiveMemory base c entry d)
      (BitVec.ofNat 64 (fastPow5 q).2) := by
  rw [fastPow5_addr _ q h1 h2, BitVec.add_assoc]
  have ha : BitVec.ofNat 64 (1184 + 16 * (q + 48).toNat) + 8#64 =
      BitVec.ofNat 64 (1184 + 16 * (q + 48).toNat + 8) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [ha]
  have hq : q = (((q + 48).toNat : Nat) : Int) - 48 := by omega
  refine nt_load_table_word base c entry d _ _ (by simp [Stage2Tables.size]; omega) ?_
  intro k hk
  rw [show 1184 + 16 * (q + 48).toNat + 8 + k = 1184 + 16 * (q + 48).toNat + (8 + k) by omega,
    nt_byteAt_fastPow5 _ _ (by omega) (by omega), ← hq]
  unfold pairByte; rw [if_neg (by omega), show 8 + k - 8 = k by omega]

/-- `ldp xt1, xt2, [xn]`. -/
theorem nt_step_ldp64_off0 {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a : BitVec 64} {rt1 rt2 rn : BitVec 5} {v1 v2 : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) =
      some (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) 0#64)))
    (hrn : s.readReg64 (.gpr rn) = a)
    (hload1 : SepLoad64 a P v1) (hload2 : SepLoad64 (a + 8#64) P v2) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc
      (((s.writeReg64 (.gpr rt1) v1).writeReg64 (.gpr rt2) v2).setPC (base + k')) P post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_ldp64 (ea := a) (wb := none) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) rfl hload1 hload2 ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

/-- `stp xt1, xt2, [xn], #imm`. -/
theorem nt_step_stp64_post {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P1 P2 : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' a imm : BitVec 64} {rt1 rt2 : Reg} {rn : BitVec 5} {v1 v2 : BitVec 64}
    (hpc : s.pc = base + k) (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.stp .W64 rt1 rt2 (.PostIndex (.gpr rn) imm)))
    (hrn : s.readReg64 (.gpr rn) = a) (hv1 : s.readReg64 rt1 = v1) (hv2 : s.readReg64 rt2 = v2)
    (hstore1 : SepStore64 a v1 P P1) (hstore2 : SepStore64 (a + 8#64) v2 P1 P2)
    (hk : k + 4#64 = k')
    (hnext : ∀ m : Memory, SepWP prog target_pc
      (((s.writeReg64 (.gpr rn) (a + imm)).setPC (base + k')).setMem m) P2 post oom) :
    SepWP prog target_pc s P post oom := by
  subst hk
  refine SepWP.step_stp64 (ea := a) (wb := some (.gpr rn, a + imm)) hpc hrun hfetch rfl
    (by simp [evalAddrMode, hrn]) rfl hv1 hv2 hstore1 hstore2 ?_ hnext
  simp [applyWriteback, BitVec.add_assoc]

end SimdJson.Stage2
