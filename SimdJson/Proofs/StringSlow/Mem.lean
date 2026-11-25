import SimdJson.Proofs.StringSlow.Vec

/-!
# `.Lstring_slow`: memory access lemmas

Loads of 16/32 input bytes (input and padding), and stores into the string buffer and the tape,
stated on `LiveMemory`, plus `blit`, the string buffer after a copy.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Generated
open SimdJson.Proofs.Stage2Prog

set_option linter.literalFetch false

open SimdJson.Proofs.Stage1Loop (u64Buf u64Set)
open SimdJson.Proofs.Stage1Bridge (inputBytes)

/-- The input followed by its 64 padding bytes, as the read-only region holds them. -/
abbrev inBuf (c : Call) : List (BitVec 8) := inputBytes c.input ++ c.padding

theorem inBuf_length (c : Call) (hwf : c.WellFormed) : (inBuf c).length = c.input.size + 64 := by
  simp [inBuf, SimdJson.Proofs.Stage1Bridge.inputBytes_length, hwf.padding_length]

/-- Eight bytes of input or padding. -/
theorem load64_in (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off : Nat)
    (hoff : off + 8 ≤ (inBuf c).length) :
    SepLoad64 (c.buf + BitVec.ofNat 64 off) (LiveMemory base c entry d)
      (ByteSlice.readLE (inBuf c) off 8) := by
  unfold LiveMemory ReadOnlyMemory
  exact SepLoad64.left (SepLoad64.of_pointsToBytes_readLE_RO rfl hoff rfl)

/-- Eight bytes into the string buffer. -/
theorem store64_str (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off : Nat)
    (v : BitVec 64) (hoff : off + 8 ≤ d.str.length) :
    SepStore64 (c.strbuf + BitVec.ofNat 64 off) v (LiveMemory base c entry d)
      (LiveMemory base c entry { d with str := ByteSlice.write64 d.str off v }) := by
  unfold LiveMemory
  exact SepStore64.right (SepStore64.right (SepStore64.right
    (SepStore64.of_pointsToBytes rfl hoff rfl)))

/-- Four bytes into the string buffer. -/
theorem store32_str (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off : Nat)
    (v : BitVec 32) (hoff : off + 4 ≤ d.str.length) :
    SepStore32 (c.strbuf + BitVec.ofNat 64 off) v (LiveMemory base c entry d)
      (LiveMemory base c entry { d with str := ByteSlice.write32 d.str off v }) := by
  unfold LiveMemory
  exact SepStore32.right (SepStore32.right (SepStore32.right
    (SepStore32.of_pointsToBytes rfl hoff rfl)))

/-- One byte into the string buffer. -/
theorem store8_str (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off : Nat)
    (v : BitVec 8) (hoff : off + 1 ≤ d.str.length) :
    SepStore8 (c.strbuf + BitVec.ofNat 64 off) v (LiveMemory base c entry d)
      (LiveMemory base c entry { d with str := ByteSlice.write8 d.str off v }) := by
  unfold LiveMemory
  exact SepStore8.right (SepStore8.right (SepStore8.right
    (SepStore8.of_pointsToBytes rfl hoff rfl)))

/-- One tape word. -/
theorem store64_tape (base : BitVec 64) (c : Call) (entry : State) (d : Data) (m : Nat)
    (v : BitVec 64) (hm : m < c.tapeCap) :
    SepStore64 (c.tape + BitVec.ofNat 64 (8 * m)) v (LiveMemory base c entry d)
      (LiveMemory base c entry { d with tape := u64Set d.tape m v }) := by
  rw [live_tape1_split base c entry d m hm, ← live_tape1_join base c entry d m hm v]
  exact SepStore64.left (SepStore64.here rfl)

theorem vec16_eq_readLE (bs : List (BitVec 8)) (off : Nat) :
    vec16 bs off = ByteSlice.readLE bs (off + 8) 8 ++ ByteSlice.readLE bs off 8 := by
  rw [vec16, ByteSlice.pack64_eq_readLE_8, ByteSlice.pack64_eq_readLE_8]

/-- `ldp qa, qb, [addr]` reading 32 bytes of input or padding at `off`. -/
theorem step_ldpQ_in {prog : Program} {target_pc : BitVec 64} {s : State}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {vt1 vt2 : BitVec 5} {addr : AddrMode} {wb : Option (Reg × BitVec 64)}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (off : Nat)
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.ldpSimd .Q128 vt1 vt2 addr))
    (hsp : checkAddrSPAligned s addr = true)
    (haddr : evalAddrMode s addr = (c.buf + BitVec.ofNat 64 off, wb))
    (hoff : off + 32 ≤ (inBuf c).length)
    (hnext : SepWP prog target_pc
      ((((applyWriteback s wb).writeVReg128 vt1 (vec16 (inBuf c) off)).writeVReg128 vt2
        (vec16 (inBuf c) (off + 16))).setPC (pc + 4#64))
      (LiveMemory base c entry d) post oom) :
    SepWP prog target_pc s (LiveMemory base c entry d) post oom := by
  have e8 : ∀ a k : Nat, c.buf + BitVec.ofNat 64 a + BitVec.ofNat 64 k =
      c.buf + BitVec.ofNat 64 (a + k) := by
    intro a k; rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine SepWP.step_ldpSimd128 (ea4 := c.buf + BitVec.ofNat 64 (off + 24))
    (v4 := ByteSlice.readLE (inBuf c) (off + 24) 8) hpc hrun hfetch hsp haddr (e8 off 8) (e8 off 16)
    (e8 (off + 16) 8)
    (load64_in base c entry d off (by omega)) (load64_in base c entry d (off + 8) (by omega))
    (load64_in base c entry d (off + 16) (by omega)) (load64_in base c entry d (off + 24) (by omega))
    ?_ hnext
  rw [vec16_eq_readLE, vec16_eq_readLE, show off + 16 + 8 = off + 24 by omega]

/-- The string buffer after a 32-byte `stp qa, qb` at `o`. -/
def write32B (bs : List (BitVec 8)) (o : Nat) (v0 v1 : BitVec 128) : List (BitVec 8) :=
  ByteSlice.write64 (ByteSlice.write64 (ByteSlice.write64 (ByteSlice.write64 bs o (v0.extractLsb' 0 64))
    (o + 8) (v0.extractLsb' 64 64)) (o + 16) (v1.extractLsb' 0 64)) (o + 24) (v1.extractLsb' 64 64)

theorem write32B_length (bs : List (BitVec 8)) (o : Nat) (v0 v1 : BitVec 128)
    (h : o + 32 ≤ bs.length) : (write32B bs o v0 v1).length = bs.length := by
  unfold write32B
  have h1 := ByteSlice.write64_length bs o (v0.extractLsb' 0 64) (by omega)
  have h2 := ByteSlice.write64_length _ (o + 8) (v0.extractLsb' 64 64) (by rw [h1]; omega)
  have h3 := ByteSlice.write64_length _ (o + 16) (v1.extractLsb' 0 64) (by rw [h2, h1]; omega)
  have h4 := ByteSlice.write64_length _ (o + 24) (v1.extractLsb' 64 64) (by rw [h3, h2, h1]; omega)
  rw [h4, h3, h2, h1]

/-- `stp qa, qb, [addr]` writing 32 bytes into the string buffer at `o`. -/
theorem step_stpQ_str {prog : Program} {target_pc : BitVec 64} {s : State}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {vt1 vt2 : BitVec 5} {addr : AddrMode} {wb : Option (Reg × BitVec 64)}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (o : Nat)
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.stpSimd .Q128 vt1 vt2 addr))
    (hsp : checkAddrSPAligned s addr = true)
    (haddr : evalAddrMode s addr = (c.strbuf + BitVec.ofNat 64 o, wb))
    (ho : o + 32 ≤ d.str.length)
    (hnext : ∀ m' : Memory, SepWP prog target_pc (((applyWriteback s wb).setPC (pc + 4#64)).setMem m')
      (LiveMemory base c entry
        { d with str := write32B d.str o (s.readVReg128 vt1) (s.readVReg128 vt2) }) post oom) :
    SepWP prog target_pc s (LiveMemory base c entry d) post oom := by
  have e8 : ∀ a k : Nat, c.strbuf + BitVec.ofNat 64 a + BitVec.ofNat 64 k =
      c.strbuf + BitVec.ofNat 64 (a + k) := by
    intro a k; rw [BitVec.add_assoc, BitVec.ofNat_add]
  have h1 := ByteSlice.write64_length d.str o ((s.readVReg128 vt1).extractLsb' 0 64) (by omega)
  have h2 := ByteSlice.write64_length _ (o + 8) ((s.readVReg128 vt1).extractLsb' 64 64) (by rw [h1]; omega)
  have h3 := ByteSlice.write64_length _ (o + 16) ((s.readVReg128 vt2).extractLsb' 0 64) (by rw [h2, h1]; omega)
  refine SepWP.step_stpSimd128 (ea4 := c.strbuf + BitVec.ofNat 64 (o + 24)) hpc hrun hfetch hsp haddr
    (e8 o 8) (e8 o 16) (e8 (o + 16) 8) rfl rfl rfl rfl
    (store64_str base c entry d o _ (by omega))
    (store64_str base c entry _ (o + 8) _ (by simp only [h1]; omega))
    (store64_str base c entry _ (o + 16) _ (by simp only [h2, h1]; omega))
    (store64_str base c entry _ (o + 24) _ (by simp only [h3, h2, h1]; omega)) rfl ?_
  exact hnext

/-- The string buffer `old` with `L` bytes of `src` from `so` copied to `dst`. -/
def blit (old src : List (BitVec 8)) (dst so L : Nat) : List (BitVec 8) :=
  (List.range old.length).map fun i =>
    if dst ≤ i ∧ i < dst + L then src.getD (so + (i - dst)) 0#8 else old.getD i 0#8

theorem blit_length (old src : List (BitVec 8)) (dst so L : Nat) :
    (blit old src dst so L).length = old.length := by
  simp [blit]

theorem getD_blit (old src : List (BitVec 8)) (dst so L i : Nat) (hi : i < old.length) :
    (blit old src dst so L).getD i 0#8 =
      if dst ≤ i ∧ i < dst + L then src.getD (so + (i - dst)) 0#8 else old.getD i 0#8 := by
  simp [blit, List.getD_eq_getElem?_getD, hi]

theorem blit_zero (old src : List (BitVec 8)) (dst so : Nat) : blit old src dst so 0 = old := by
  apply ByteSlice.ext_getD (blit_length _ _ _ _ _)
  intro i hi
  rw [blit_length] at hi
  rw [getD_blit _ _ _ _ _ _ hi, if_neg (by omega)]

theorem extract_lo (a b : BitVec 64) : (a ++ b).extractLsb' 0 64 = b := by bv_decide
theorem extract_hi (a b : BitVec 64) : (a ++ b).extractLsb' 64 64 = a := by bv_decide

theorem getD_write32B (bs : List (BitVec 8)) (o : Nat) (v0 v1 : BitVec 128) (i : Nat)
    (h : o + 32 ≤ bs.length) :
    (write32B bs o v0 v1).getD i 0#8 =
      if o ≤ i ∧ i < o + 8 then (v0.extractLsb' 0 64).extractLsb' (8 * (i - o)) 8
      else if o + 8 ≤ i ∧ i < o + 16 then (v0.extractLsb' 64 64).extractLsb' (8 * (i - (o + 8))) 8
      else if o + 16 ≤ i ∧ i < o + 24 then (v1.extractLsb' 0 64).extractLsb' (8 * (i - (o + 16))) 8
      else if o + 24 ≤ i ∧ i < o + 32 then (v1.extractLsb' 64 64).extractLsb' (8 * (i - (o + 24))) 8
      else bs.getD i 0#8 := by
  unfold write32B
  have h1 := ByteSlice.write64_length bs o (v0.extractLsb' 0 64) (by omega)
  have h2 := ByteSlice.write64_length _ (o + 8) (v0.extractLsb' 64 64) (by rw [h1]; omega)
  have h3 := ByteSlice.write64_length _ (o + 16) (v1.extractLsb' 0 64) (by rw [h2, h1]; omega)
  rw [ByteSlice.getD_write64 _ _ _ _ _ (by rw [h3, h2, h1]; omega),
    ByteSlice.getD_write64 _ _ _ _ _ (by rw [h2, h1]; omega),
    ByteSlice.getD_write64 _ _ _ _ _ (by rw [h1]; omega),
    ByteSlice.getD_write64 _ _ _ _ _ (by omega)]
  by_cases a1 : o ≤ i ∧ i < o + 8
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos a1, if_pos a1]
  · by_cases a2 : o + 8 ≤ i ∧ i < o + 16
    · rw [if_neg (by omega), if_neg (by omega), if_pos a2, if_neg a1, if_pos a2]
    · by_cases a3 : o + 16 ≤ i ∧ i < o + 24
      · rw [if_neg (by omega), if_pos a3, if_neg a1, if_neg a2, if_pos a3]
      · simp only [if_neg a1, if_neg a2, if_neg a3, show o + 24 + 8 = o + 32 by omega]

/-- A 32-byte block of `src` stored right after a copied stretch extends it. -/
theorem write32B_blit (old src : List (BitVec 8)) (dst so L : Nat)
    (h : dst + L + 32 ≤ old.length) :
    write32B (blit old src dst so L) (dst + L) (vec16 src (so + L)) (vec16 src (so + L + 16)) =
      blit old src dst so (L + 32) := by
  have hl := blit_length old src dst so L
  apply ByteSlice.ext_getD (by rw [write32B_length _ _ _ _ (by omega), hl, blit_length])
  intro i hi
  rw [write32B_length _ _ _ _ (by omega), hl] at hi
  rw [getD_write32B _ _ _ _ _ (by omega), getD_blit _ _ _ _ _ _ hi, getD_blit _ _ _ _ _ _ hi]
  simp only [vec16_eq_readLE, extract_lo, extract_hi]
  by_cases a1 : dst + L ≤ i ∧ i < dst + L + 8
  · rw [if_pos a1, if_pos (by omega), ByteSlice.extractLsb'_readLE _ _ _ _ (by omega),
      if_pos (by omega)]
    congr 1; omega
  · by_cases a2 : dst + L + 8 ≤ i ∧ i < dst + L + 16
    · rw [if_neg a1, if_pos a2, if_pos (by omega), ByteSlice.extractLsb'_readLE _ _ _ _ (by omega),
        if_pos (by omega)]
      congr 1; omega
    · by_cases a3 : dst + L + 16 ≤ i ∧ i < dst + L + 24
      · rw [if_neg a1, if_neg a2, if_pos a3, if_pos (by omega),
          ByteSlice.extractLsb'_readLE _ _ _ _ (by omega), if_pos (by omega)]
        congr 1; omega
      · by_cases a4 : dst + L + 24 ≤ i ∧ i < dst + L + 32
        · rw [if_neg a1, if_neg a2, if_neg a3, if_pos a4, if_pos (by omega),
            ByteSlice.extractLsb'_readLE _ _ _ _ (by omega), if_pos (by omega)]
          congr 1; omega
        · rw [if_neg a1, if_neg a2, if_neg a3, if_neg a4]
          by_cases a5 : dst ≤ i ∧ i < dst + L
          · rw [if_pos a5, if_pos (by omega)]
          · rw [if_neg a5, if_neg (by omega)]

end SimdJson.Stage2
