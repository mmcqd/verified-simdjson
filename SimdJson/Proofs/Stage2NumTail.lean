import SimdJson.Proofs.NumTail.Decodes
import SimdJson.Proofs.NumTail.Decodes2
import SimdJson.Proofs.NumTail.ElExec
import SimdJson.Proofs.NumTail.ExpExec

/-!
# Stage 2 numbers: the inline exponent parser and the inline Eisel–Lemire conversion

Site-generic lemmas (in `NumTail/`):

* `el_inline_spec` (`NumTail/ElExec.lean`): the macro `EISEL_LEMIRE_Q48 slow, zero` computes
  `elInline` (`Model/Stage2Float.lean`): `zero` on `sig = 0`, `slow` when `elInline` defers,
  otherwise the two tape words `'d' << 56` and `signBit neg + bits`;
* `fast_exp_spec` (`NumTail/ExpExec.lean`): the exponent parser at label `6:` of `NUMBER`
  computes `fastExp` (`Model/Stage2Number.lean`): `.Lfail`, label `9:` (`.generic`), or the
  exponent `e` and the byte after it, with `fastExp … = if isTerminator (rd q) then .el sig e q
  else .fail`.

Here they are instantiated at the eight sites of the two expansions of `NUMBER` (`.La_num`,
`.Lo_num`), with the fetch hypotheses discharged by `stage2_fetch`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Spec SimdJson.Format SimdJson.Generated
open SimdJson.Model.Stage2 (elInline signBit fastExp FastScan isTerminator)
open SimdJson.Proofs.Stage2Prog
open SimdJson.Proofs.Stage1Loop (u64Set)

set_option linter.literalFetch false

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `21: EISEL_LEMIRE_Q48 24f, 240f` in the array expansion (`0x594`; `240:` at `0x7a0`, `24:` at `0x7ac`). -/
theorem el_inline_arr21 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (sig : Nat) (e : Int) (neg : Bool) (m : Nat)
    (hpc : s.pc = base + 0x594#64) (hrun : s.status = .Running)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = if neg then 1#64 else 0#64)
    (hx27 : s.readReg64 .x27 = c.tables + 1952#64)
    (hx26 : s.readReg64 .x26 = 0x6400000000000000#64)
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * m)) (hm : m + 1 < c.tapeCap)
    (hzero : sig = 0 → ∀ s' : State, s'.pc = base + 0x7a0#64 → KeepsVT [] [] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hslow : 0 < sig → elInline sig e = none → ∀ s' : State, s'.pc = base + 0x7ac#64 →
      KeepsVT [.x10, .x12, .x15] [0#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hdone : 0 < sig → ∀ bits : Nat, elInline sig e = some bits → ∀ s' : State,
      s'.pc = base + 0x60c#64 → KeepsVT [.x4, .x10, .x12, .x14, .x15] [0#5] s s' →
      s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (m + 2)) →
      SepWP (machineCode base) target_pc s'
        (LiveMemory base c entry { d with tape := (u64Set (u64Set d.tape m 0x6400000000000000#64)
          (m + 1) (BitVec.ofNat 64 (signBit neg + bits))) }) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  refine el_inline_spec base c entry d s 0x594#64 524#64 524#64 480#64 452#64 _ _ sig e neg m hpc hrun
    (by simpa using stage2_fetch base ntail_decode_0x594) (by simpa using stage2_fetch base ntail_decode_0x598)
    (by simpa using stage2_fetch base ntail_decode_0x59c) (by simpa using stage2_fetch base ntail_decode_0x5a0)
    (by simpa using stage2_fetch base ntail_decode_0x5a4) (by simpa using stage2_fetch base ntail_decode_0x5a8)
    (by simpa using stage2_fetch base ntail_decode_0x5ac) (by simpa using stage2_fetch base ntail_decode_0x5b0)
    (by simpa using stage2_fetch base ntail_decode_0x5b4) (by simpa using stage2_fetch base ntail_decode_0x5b8)
    (by simpa using stage2_fetch base ntail_decode_0x5bc) (by simpa using stage2_fetch base ntail_decode_0x5c0)
    (by simpa using stage2_fetch base ntail_decode_0x5c4) (by simpa using stage2_fetch base ntail_decode_0x5c8)
    (by simpa using stage2_fetch base ntail_decode_0x5cc) (by simpa using stage2_fetch base ntail_decode_0x5d0)
    (by simpa using stage2_fetch base ntail_decode_0x5d4) (by simpa using stage2_fetch base ntail_decode_0x5d8)
    (by simpa using stage2_fetch base ntail_decode_0x5dc) (by simpa using stage2_fetch base ntail_decode_0x5e0)
    (by simpa using stage2_fetch base ntail_decode_0x5e4) (by simpa using stage2_fetch base ntail_decode_0x5e8)
    (by simpa using stage2_fetch base ntail_decode_0x5ec) (by simpa using stage2_fetch base ntail_decode_0x5f0)
    (by simpa using stage2_fetch base ntail_decode_0x5f4) (by simpa using stage2_fetch base ntail_decode_0x5f8)
    (by simpa using stage2_fetch base ntail_decode_0x5fc) (by simpa using stage2_fetch base ntail_decode_0x600)
    (by simpa using stage2_fetch base ntail_decode_0x604) (by simpa using stage2_fetch base ntail_decode_0x608)
    (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
    (by simp [BitVec.add_assoc]) hx14 hsig hx13 he1 he2 hx11 hx27 hx26 hx4 hm hzero hslow ?_
  simpa using hdone

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `22: EISEL_LEMIRE_Q48 25f, 250f` in the array expansion (`0x7b8`; `250:` at `0x838`, `25:` at `0x844`). -/
theorem el_inline_arr22 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (sig : Nat) (e : Int) (neg : Bool) (m : Nat)
    (hpc : s.pc = base + 0x7b8#64) (hrun : s.status = .Running)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = if neg then 1#64 else 0#64)
    (hx27 : s.readReg64 .x27 = c.tables + 1952#64)
    (hx26 : s.readReg64 .x26 = 0x6400000000000000#64)
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * m)) (hm : m + 1 < c.tapeCap)
    (hzero : sig = 0 → ∀ s' : State, s'.pc = base + 0x838#64 → KeepsVT [] [] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hslow : 0 < sig → elInline sig e = none → ∀ s' : State, s'.pc = base + 0x844#64 →
      KeepsVT [.x10, .x12, .x15] [0#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hdone : 0 < sig → ∀ bits : Nat, elInline sig e = some bits → ∀ s' : State,
      s'.pc = base + 0x830#64 → KeepsVT [.x4, .x10, .x12, .x14, .x15] [0#5] s s' →
      s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (m + 2)) →
      SepWP (machineCode base) target_pc s'
        (LiveMemory base c entry { d with tape := (u64Set (u64Set d.tape m 0x6400000000000000#64)
          (m + 1) (BitVec.ofNat 64 (signBit neg + bits))) }) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  refine el_inline_spec base c entry d s 0x7b8#64 128#64 128#64 84#64 56#64 _ _ sig e neg m hpc hrun
    (by simpa using stage2_fetch base ntail_decode_0x7b8) (by simpa using stage2_fetch base ntail_decode_0x7bc)
    (by simpa using stage2_fetch base ntail_decode_0x7c0) (by simpa using stage2_fetch base ntail_decode_0x7c4)
    (by simpa using stage2_fetch base ntail_decode_0x7c8) (by simpa using stage2_fetch base ntail_decode_0x7cc)
    (by simpa using stage2_fetch base ntail_decode_0x7d0) (by simpa using stage2_fetch base ntail_decode_0x7d4)
    (by simpa using stage2_fetch base ntail_decode_0x7d8) (by simpa using stage2_fetch base ntail_decode_0x7dc)
    (by simpa using stage2_fetch base ntail_decode_0x7e0) (by simpa using stage2_fetch base ntail_decode_0x7e4)
    (by simpa using stage2_fetch base ntail_decode_0x7e8) (by simpa using stage2_fetch base ntail_decode_0x7ec)
    (by simpa using stage2_fetch base ntail_decode_0x7f0) (by simpa using stage2_fetch base ntail_decode_0x7f4)
    (by simpa using stage2_fetch base ntail_decode_0x7f8) (by simpa using stage2_fetch base ntail_decode_0x7fc)
    (by simpa using stage2_fetch base ntail_decode_0x800) (by simpa using stage2_fetch base ntail_decode_0x804)
    (by simpa using stage2_fetch base ntail_decode_0x808) (by simpa using stage2_fetch base ntail_decode_0x80c)
    (by simpa using stage2_fetch base ntail_decode_0x810) (by simpa using stage2_fetch base ntail_decode_0x814)
    (by simpa using stage2_fetch base ntail_decode_0x818) (by simpa using stage2_fetch base ntail_decode_0x81c)
    (by simpa using stage2_fetch base ntail_decode_0x820) (by simpa using stage2_fetch base ntail_decode_0x824)
    (by simpa using stage2_fetch base ntail_decode_0x828) (by simpa using stage2_fetch base ntail_decode_0x82c)
    (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
    (by simp [BitVec.add_assoc]) hx14 hsig hx13 he1 he2 hx11 hx27 hx26 hx4 hm hzero hslow ?_
  simpa using hdone

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `23: EISEL_LEMIRE_Q48 26f, 260f` in the array expansion (`0x850`; `260:` at `0x8cc`, `26:` at `0x8d8`). -/
theorem el_inline_arr23 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (sig : Nat) (e : Int) (neg : Bool) (m : Nat)
    (hpc : s.pc = base + 0x850#64) (hrun : s.status = .Running)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = if neg then 1#64 else 0#64)
    (hx27 : s.readReg64 .x27 = c.tables + 1952#64)
    (hx26 : s.readReg64 .x26 = 0x6400000000000000#64)
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * m)) (hm : m + 1 < c.tapeCap)
    (hzero : sig = 0 → ∀ s' : State, s'.pc = base + 0x8cc#64 → KeepsVT [] [] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hslow : 0 < sig → elInline sig e = none → ∀ s' : State, s'.pc = base + 0x8d8#64 →
      KeepsVT [.x10, .x12, .x15] [0#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hdone : 0 < sig → ∀ bits : Nat, elInline sig e = some bits → ∀ s' : State,
      s'.pc = base + 0x8c8#64 → KeepsVT [.x4, .x10, .x12, .x14, .x15] [0#5] s s' →
      s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (m + 2)) →
      SepWP (machineCode base) target_pc s'
        (LiveMemory base c entry { d with tape := (u64Set (u64Set d.tape m 0x6400000000000000#64)
          (m + 1) (BitVec.ofNat 64 (signBit neg + bits))) }) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  refine el_inline_spec base c entry d s 0x850#64 124#64 124#64 80#64 52#64 _ _ sig e neg m hpc hrun
    (by simpa using stage2_fetch base ntail_decode_0x850) (by simpa using stage2_fetch base ntail_decode_0x854)
    (by simpa using stage2_fetch base ntail_decode_0x858) (by simpa using stage2_fetch base ntail_decode_0x85c)
    (by simpa using stage2_fetch base ntail_decode_0x860) (by simpa using stage2_fetch base ntail_decode_0x864)
    (by simpa using stage2_fetch base ntail_decode_0x868) (by simpa using stage2_fetch base ntail_decode_0x86c)
    (by simpa using stage2_fetch base ntail_decode_0x870) (by simpa using stage2_fetch base ntail_decode_0x874)
    (by simpa using stage2_fetch base ntail_decode_0x878) (by simpa using stage2_fetch base ntail_decode_0x87c)
    (by simpa using stage2_fetch base ntail_decode_0x880) (by simpa using stage2_fetch base ntail_decode_0x884)
    (by simpa using stage2_fetch base ntail_decode_0x888) (by simpa using stage2_fetch base ntail_decode_0x88c)
    (by simpa using stage2_fetch base ntail_decode_0x890) (by simpa using stage2_fetch base ntail_decode_0x894)
    (by simpa using stage2_fetch base ntail_decode_0x898) (by simpa using stage2_fetch base ntail_decode_0x89c)
    (by simpa using stage2_fetch base ntail_decode_0x8a0) (by simpa using stage2_fetch base ntail_decode_0x8a4)
    (by simpa using stage2_fetch base ntail_decode_0x8a8) (by simpa using stage2_fetch base ntail_decode_0x8ac)
    (by simpa using stage2_fetch base ntail_decode_0x8b0) (by simpa using stage2_fetch base ntail_decode_0x8b4)
    (by simpa using stage2_fetch base ntail_decode_0x8b8) (by simpa using stage2_fetch base ntail_decode_0x8bc)
    (by simpa using stage2_fetch base ntail_decode_0x8c0) (by simpa using stage2_fetch base ntail_decode_0x8c4)
    (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
    (by simp [BitVec.add_assoc]) hx14 hsig hx13 he1 he2 hx11 hx27 hx26 hx4 hm hzero hslow ?_
  simpa using hdone

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- The exponent parser `6:` in the array expansion (`0x6dc`; `.Lfail` at `0x19d4`, `9:` at `0x8e4`). -/
theorem fast_exp_arr {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (rd : Nat → UInt8) (sig : Nat) (ebase : Int) (x : Nat) (hwf : c.WellFormed)
    (hpc : s.pc = base + 0x6dc#64) (hrun : s.status = .Running)
    (hrd : ∀ i, i < c.input.size + 64 → (rd i).toBitVec = padByte c i)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 x) (hx : x + 6 ≤ c.input.size + 64)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 ebase)
    (hfail : fastExp rd sig ebase x = .fail → ∀ s' : State, s'.pc = base + 0x19d4#64 →
      KeepsVT [.x10, .x12, .x13, .x14, .x15] [0#5, 1#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hgen : fastExp rd sig ebase x = .generic → ∀ s' : State, s'.pc = base + 0x8e4#64 →
      KeepsVT [.x10, .x12, .x13, .x14, .x15] [0#5, 1#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hnum : ∀ (e : Int) (q : Nat),
      fastExp rd sig ebase x = (if isTerminator (rd q) then .el sig e q else .fail) →
      x + 2 ≤ q → q ≤ x + 5 → -999 ≤ e - ebase → e - ebase ≤ 999 →
      ∀ s' : State, s'.pc = base + 0x784#64 →
      KeepsVT [.x10, .x12, .x13, .x14, .x15] [0#5, 1#5] s s' →
      s'.readReg64 .x14 = BitVec.ofNat 64 sig → s'.readReg64 .x13 = BitVec.ofInt 64 e →
      s'.readReg64 .x10 = (rd q).toBitVec.zeroExtend 64 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  refine fast_exp_spec base c entry d s 0x6dc#64 4808#64 392#64 _ _ rd sig ebase x hwf hpc hrun
    (by simpa using stage2_fetch base ntail_decode_0x6dc) (by simpa using stage2_fetch base ntail_decode_0x6e0)
    (by simpa using stage2_fetch base ntail_decode_0x6e4) (by simpa using stage2_fetch base ntail_decode_0x6e8)
    (by simpa using stage2_fetch base ntail_decode_0x6ec) (by simpa using stage2_fetch base ntail_decode_0x6f0)
    (by simpa using stage2_fetch base ntail_decode_0x6f4) (by simpa using stage2_fetch base ntail_decode_0x6f8)
    (by simpa using stage2_fetch base ntail_decode_0x6fc) (by simpa using stage2_fetch base ntail_decode_0x700)
    (by simpa using stage2_fetch base ntail_decode_0x704) (by simpa using stage2_fetch base ntail_decode_0x708)
    (by simpa using stage2_fetch base ntail_decode_0x70c) (by simpa using stage2_fetch base ntail_decode_0x710)
    (by simpa using stage2_fetch base ntail_decode_0x714) (by simpa using stage2_fetch base ntail_decode_0x718)
    (by simpa using stage2_fetch base ntail_decode_0x71c) (by simpa using stage2_fetch base ntail_decode_0x720)
    (by simpa using stage2_fetch base ntail_decode_0x724) (by simpa using stage2_fetch base ntail_decode_0x728)
    (by simpa using stage2_fetch base ntail_decode_0x72c) (by simpa using stage2_fetch base ntail_decode_0x730)
    (by simpa using stage2_fetch base ntail_decode_0x734) (by simpa using stage2_fetch base ntail_decode_0x738)
    (by simpa using stage2_fetch base ntail_decode_0x73c) (by simpa using stage2_fetch base ntail_decode_0x740)
    (by simpa using stage2_fetch base ntail_decode_0x744) (by simpa using stage2_fetch base ntail_decode_0x748)
    (by simpa using stage2_fetch base ntail_decode_0x74c) (by simpa using stage2_fetch base ntail_decode_0x750)
    (by simpa using stage2_fetch base ntail_decode_0x754) (by simpa using stage2_fetch base ntail_decode_0x758)
    (by simpa using stage2_fetch base ntail_decode_0x75c) (by simpa using stage2_fetch base ntail_decode_0x760)
    (by simpa using stage2_fetch base ntail_decode_0x764) (by simpa using stage2_fetch base ntail_decode_0x768)
    (by simpa using stage2_fetch base ntail_decode_0x76c) (by simpa using stage2_fetch base ntail_decode_0x770)
    (by simpa using stage2_fetch base ntail_decode_0x774) (by simpa using stage2_fetch base ntail_decode_0x778)
    (by simpa using stage2_fetch base ntail_decode_0x77c) (by simpa using stage2_fetch base ntail_decode_0x780)
    (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc]) hrd hx12 hx hx14 hx13 hfail hgen ?_
  simpa using hnum

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `21: EISEL_LEMIRE_Q48 24f, 240f` in the object expansion (`0x1110`; `240:` at `0x13a0`, `24:` at `0x13ac`). -/
theorem el_inline_obj21 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (sig : Nat) (e : Int) (neg : Bool) (m : Nat)
    (hpc : s.pc = base + 0x1110#64) (hrun : s.status = .Running)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = if neg then 1#64 else 0#64)
    (hx27 : s.readReg64 .x27 = c.tables + 1952#64)
    (hx26 : s.readReg64 .x26 = 0x6400000000000000#64)
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * m)) (hm : m + 1 < c.tapeCap)
    (hzero : sig = 0 → ∀ s' : State, s'.pc = base + 0x13a0#64 → KeepsVT [] [] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hslow : 0 < sig → elInline sig e = none → ∀ s' : State, s'.pc = base + 0x13ac#64 →
      KeepsVT [.x10, .x12, .x15] [0#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hdone : 0 < sig → ∀ bits : Nat, elInline sig e = some bits → ∀ s' : State,
      s'.pc = base + 0x1188#64 → KeepsVT [.x4, .x10, .x12, .x14, .x15] [0#5] s s' →
      s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (m + 2)) →
      SepWP (machineCode base) target_pc s'
        (LiveMemory base c entry { d with tape := (u64Set (u64Set d.tape m 0x6400000000000000#64)
          (m + 1) (BitVec.ofNat 64 (signBit neg + bits))) }) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  refine el_inline_spec base c entry d s 0x1110#64 656#64 656#64 612#64 584#64 _ _ sig e neg m hpc hrun
    (by simpa using stage2_fetch base ntail_decode_0x1110) (by simpa using stage2_fetch base ntail_decode_0x1114)
    (by simpa using stage2_fetch base ntail_decode_0x1118) (by simpa using stage2_fetch base ntail_decode_0x111c)
    (by simpa using stage2_fetch base ntail_decode_0x1120) (by simpa using stage2_fetch base ntail_decode_0x1124)
    (by simpa using stage2_fetch base ntail_decode_0x1128) (by simpa using stage2_fetch base ntail_decode_0x112c)
    (by simpa using stage2_fetch base ntail_decode_0x1130) (by simpa using stage2_fetch base ntail_decode_0x1134)
    (by simpa using stage2_fetch base ntail_decode_0x1138) (by simpa using stage2_fetch base ntail_decode_0x113c)
    (by simpa using stage2_fetch base ntail_decode_0x1140) (by simpa using stage2_fetch base ntail_decode_0x1144)
    (by simpa using stage2_fetch base ntail_decode_0x1148) (by simpa using stage2_fetch base ntail_decode_0x114c)
    (by simpa using stage2_fetch base ntail_decode_0x1150) (by simpa using stage2_fetch base ntail_decode_0x1154)
    (by simpa using stage2_fetch base ntail_decode_0x1158) (by simpa using stage2_fetch base ntail_decode_0x115c)
    (by simpa using stage2_fetch base ntail_decode_0x1160) (by simpa using stage2_fetch base ntail_decode_0x1164)
    (by simpa using stage2_fetch base ntail_decode_0x1168) (by simpa using stage2_fetch base ntail_decode_0x116c)
    (by simpa using stage2_fetch base ntail_decode_0x1170) (by simpa using stage2_fetch base ntail_decode_0x1174)
    (by simpa using stage2_fetch base ntail_decode_0x1178) (by simpa using stage2_fetch base ntail_decode_0x117c)
    (by simpa using stage2_fetch base ntail_decode_0x1180) (by simpa using stage2_fetch base ntail_decode_0x1184)
    (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
    (by simp [BitVec.add_assoc]) hx14 hsig hx13 he1 he2 hx11 hx27 hx26 hx4 hm hzero hslow ?_
  simpa using hdone

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `22: EISEL_LEMIRE_Q48 25f, 250f` in the object expansion (`0x13b8`; `250:` at `0x1438`, `25:` at `0x1444`). -/
theorem el_inline_obj22 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (sig : Nat) (e : Int) (neg : Bool) (m : Nat)
    (hpc : s.pc = base + 0x13b8#64) (hrun : s.status = .Running)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = if neg then 1#64 else 0#64)
    (hx27 : s.readReg64 .x27 = c.tables + 1952#64)
    (hx26 : s.readReg64 .x26 = 0x6400000000000000#64)
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * m)) (hm : m + 1 < c.tapeCap)
    (hzero : sig = 0 → ∀ s' : State, s'.pc = base + 0x1438#64 → KeepsVT [] [] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hslow : 0 < sig → elInline sig e = none → ∀ s' : State, s'.pc = base + 0x1444#64 →
      KeepsVT [.x10, .x12, .x15] [0#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hdone : 0 < sig → ∀ bits : Nat, elInline sig e = some bits → ∀ s' : State,
      s'.pc = base + 0x1430#64 → KeepsVT [.x4, .x10, .x12, .x14, .x15] [0#5] s s' →
      s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (m + 2)) →
      SepWP (machineCode base) target_pc s'
        (LiveMemory base c entry { d with tape := (u64Set (u64Set d.tape m 0x6400000000000000#64)
          (m + 1) (BitVec.ofNat 64 (signBit neg + bits))) }) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  refine el_inline_spec base c entry d s 0x13b8#64 128#64 128#64 84#64 56#64 _ _ sig e neg m hpc hrun
    (by simpa using stage2_fetch base ntail_decode_0x13b8) (by simpa using stage2_fetch base ntail_decode_0x13bc)
    (by simpa using stage2_fetch base ntail_decode_0x13c0) (by simpa using stage2_fetch base ntail_decode_0x13c4)
    (by simpa using stage2_fetch base ntail_decode_0x13c8) (by simpa using stage2_fetch base ntail_decode_0x13cc)
    (by simpa using stage2_fetch base ntail_decode_0x13d0) (by simpa using stage2_fetch base ntail_decode_0x13d4)
    (by simpa using stage2_fetch base ntail_decode_0x13d8) (by simpa using stage2_fetch base ntail_decode_0x13dc)
    (by simpa using stage2_fetch base ntail_decode_0x13e0) (by simpa using stage2_fetch base ntail_decode_0x13e4)
    (by simpa using stage2_fetch base ntail_decode_0x13e8) (by simpa using stage2_fetch base ntail_decode_0x13ec)
    (by simpa using stage2_fetch base ntail_decode_0x13f0) (by simpa using stage2_fetch base ntail_decode_0x13f4)
    (by simpa using stage2_fetch base ntail_decode_0x13f8) (by simpa using stage2_fetch base ntail_decode_0x13fc)
    (by simpa using stage2_fetch base ntail_decode_0x1400) (by simpa using stage2_fetch base ntail_decode_0x1404)
    (by simpa using stage2_fetch base ntail_decode_0x1408) (by simpa using stage2_fetch base ntail_decode_0x140c)
    (by simpa using stage2_fetch base ntail_decode_0x1410) (by simpa using stage2_fetch base ntail_decode_0x1414)
    (by simpa using stage2_fetch base ntail_decode_0x1418) (by simpa using stage2_fetch base ntail_decode_0x141c)
    (by simpa using stage2_fetch base ntail_decode_0x1420) (by simpa using stage2_fetch base ntail_decode_0x1424)
    (by simpa using stage2_fetch base ntail_decode_0x1428) (by simpa using stage2_fetch base ntail_decode_0x142c)
    (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
    (by simp [BitVec.add_assoc]) hx14 hsig hx13 he1 he2 hx11 hx27 hx26 hx4 hm hzero hslow ?_
  simpa using hdone

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- `23: EISEL_LEMIRE_Q48 26f, 260f` in the object expansion (`0x1450`; `260:` at `0x14cc`, `26:` at `0x14d8`). -/
theorem el_inline_obj23 {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (sig : Nat) (e : Int) (neg : Bool) (m : Nat)
    (hpc : s.pc = base + 0x1450#64) (hrun : s.status = .Running)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig) (hsig : sig < 2 ^ 64)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 e) (he1 : -2 ^ 63 ≤ e) (he2 : e < 2 ^ 63)
    (hx11 : s.readReg64 .x11 = if neg then 1#64 else 0#64)
    (hx27 : s.readReg64 .x27 = c.tables + 1952#64)
    (hx26 : s.readReg64 .x26 = 0x6400000000000000#64)
    (hx4 : s.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * m)) (hm : m + 1 < c.tapeCap)
    (hzero : sig = 0 → ∀ s' : State, s'.pc = base + 0x14cc#64 → KeepsVT [] [] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hslow : 0 < sig → elInline sig e = none → ∀ s' : State, s'.pc = base + 0x14d8#64 →
      KeepsVT [.x10, .x12, .x15] [0#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hdone : 0 < sig → ∀ bits : Nat, elInline sig e = some bits → ∀ s' : State,
      s'.pc = base + 0x14c8#64 → KeepsVT [.x4, .x10, .x12, .x14, .x15] [0#5] s s' →
      s'.readReg64 .x4 = c.tape + BitVec.ofNat 64 (8 * (m + 2)) →
      SepWP (machineCode base) target_pc s'
        (LiveMemory base c entry { d with tape := (u64Set (u64Set d.tape m 0x6400000000000000#64)
          (m + 1) (BitVec.ofNat 64 (signBit neg + bits))) }) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  refine el_inline_spec base c entry d s 0x1450#64 124#64 124#64 80#64 52#64 _ _ sig e neg m hpc hrun
    (by simpa using stage2_fetch base ntail_decode_0x1450) (by simpa using stage2_fetch base ntail_decode_0x1454)
    (by simpa using stage2_fetch base ntail_decode_0x1458) (by simpa using stage2_fetch base ntail_decode_0x145c)
    (by simpa using stage2_fetch base ntail_decode_0x1460) (by simpa using stage2_fetch base ntail_decode_0x1464)
    (by simpa using stage2_fetch base ntail_decode_0x1468) (by simpa using stage2_fetch base ntail_decode_0x146c)
    (by simpa using stage2_fetch base ntail_decode_0x1470) (by simpa using stage2_fetch base ntail_decode_0x1474)
    (by simpa using stage2_fetch base ntail_decode_0x1478) (by simpa using stage2_fetch base ntail_decode_0x147c)
    (by simpa using stage2_fetch base ntail_decode_0x1480) (by simpa using stage2_fetch base ntail_decode_0x1484)
    (by simpa using stage2_fetch base ntail_decode_0x1488) (by simpa using stage2_fetch base ntail_decode_0x148c)
    (by simpa using stage2_fetch base ntail_decode_0x1490) (by simpa using stage2_fetch base ntail_decode_0x1494)
    (by simpa using stage2_fetch base ntail_decode_0x1498) (by simpa using stage2_fetch base ntail_decode_0x149c)
    (by simpa using stage2_fetch base ntail_decode_0x14a0) (by simpa using stage2_fetch base ntail_decode_0x14a4)
    (by simpa using stage2_fetch base ntail_decode_0x14a8) (by simpa using stage2_fetch base ntail_decode_0x14ac)
    (by simpa using stage2_fetch base ntail_decode_0x14b0) (by simpa using stage2_fetch base ntail_decode_0x14b4)
    (by simpa using stage2_fetch base ntail_decode_0x14b8) (by simpa using stage2_fetch base ntail_decode_0x14bc)
    (by simpa using stage2_fetch base ntail_decode_0x14c0) (by simpa using stage2_fetch base ntail_decode_0x14c4)
    (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc])
    (by simp [BitVec.add_assoc]) hx14 hsig hx13 he1 he2 hx11 hx27 hx26 hx4 hm hzero hslow ?_
  simpa using hdone

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- The exponent parser `6:` in the object expansion (`0x12dc`; `.Lfail` at `0x19d4`, `9:` at `0x14e4`). -/
theorem fast_exp_obj {target_pc : BitVec 64} {post : State → SepProp → Prop}
    (base : BitVec 64) (c : Call) (entry : State) (d : Data) (s : State)
    (rd : Nat → UInt8) (sig : Nat) (ebase : Int) (x : Nat) (hwf : c.WellFormed)
    (hpc : s.pc = base + 0x12dc#64) (hrun : s.status = .Running)
    (hrd : ∀ i, i < c.input.size + 64 → (rd i).toBitVec = padByte c i)
    (hx12 : s.readReg64 .x12 = c.buf + BitVec.ofNat 64 x) (hx : x + 6 ≤ c.input.size + 64)
    (hx14 : s.readReg64 .x14 = BitVec.ofNat 64 sig)
    (hx13 : s.readReg64 .x13 = BitVec.ofInt 64 ebase)
    (hfail : fastExp rd sig ebase x = .fail → ∀ s' : State, s'.pc = base + 0x19d4#64 →
      KeepsVT [.x10, .x12, .x13, .x14, .x15] [0#5, 1#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hgen : fastExp rd sig ebase x = .generic → ∀ s' : State, s'.pc = base + 0x14e4#64 →
      KeepsVT [.x10, .x12, .x13, .x14, .x15] [0#5, 1#5] s s' →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post)
    (hnum : ∀ (e : Int) (q : Nat),
      fastExp rd sig ebase x = (if isTerminator (rd q) then .el sig e q else .fail) →
      x + 2 ≤ q → q ≤ x + 5 → -999 ≤ e - ebase → e - ebase ≤ 999 →
      ∀ s' : State, s'.pc = base + 0x1384#64 →
      KeepsVT [.x10, .x12, .x13, .x14, .x15] [0#5, 1#5] s s' →
      s'.readReg64 .x14 = BitVec.ofNat 64 sig → s'.readReg64 .x13 = BitVec.ofInt 64 e →
      s'.readReg64 .x10 = (rd q).toBitVec.zeroExtend 64 →
      SepWP (machineCode base) target_pc s' (LiveMemory base c entry d) post) :
    SepWP (machineCode base) target_pc s (LiveMemory base c entry d) post := by
  refine fast_exp_spec base c entry d s 0x12dc#64 1736#64 392#64 _ _ rd sig ebase x hwf hpc hrun
    (by simpa using stage2_fetch base ntail_decode_0x12dc) (by simpa using stage2_fetch base ntail_decode_0x12e0)
    (by simpa using stage2_fetch base ntail_decode_0x12e4) (by simpa using stage2_fetch base ntail_decode_0x12e8)
    (by simpa using stage2_fetch base ntail_decode_0x12ec) (by simpa using stage2_fetch base ntail_decode_0x12f0)
    (by simpa using stage2_fetch base ntail_decode_0x12f4) (by simpa using stage2_fetch base ntail_decode_0x12f8)
    (by simpa using stage2_fetch base ntail_decode_0x12fc) (by simpa using stage2_fetch base ntail_decode_0x1300)
    (by simpa using stage2_fetch base ntail_decode_0x1304) (by simpa using stage2_fetch base ntail_decode_0x1308)
    (by simpa using stage2_fetch base ntail_decode_0x130c) (by simpa using stage2_fetch base ntail_decode_0x1310)
    (by simpa using stage2_fetch base ntail_decode_0x1314) (by simpa using stage2_fetch base ntail_decode_0x1318)
    (by simpa using stage2_fetch base ntail_decode_0x131c) (by simpa using stage2_fetch base ntail_decode_0x1320)
    (by simpa using stage2_fetch base ntail_decode_0x1324) (by simpa using stage2_fetch base ntail_decode_0x1328)
    (by simpa using stage2_fetch base ntail_decode_0x132c) (by simpa using stage2_fetch base ntail_decode_0x1330)
    (by simpa using stage2_fetch base ntail_decode_0x1334) (by simpa using stage2_fetch base ntail_decode_0x1338)
    (by simpa using stage2_fetch base ntail_decode_0x133c) (by simpa using stage2_fetch base ntail_decode_0x1340)
    (by simpa using stage2_fetch base ntail_decode_0x1344) (by simpa using stage2_fetch base ntail_decode_0x1348)
    (by simpa using stage2_fetch base ntail_decode_0x134c) (by simpa using stage2_fetch base ntail_decode_0x1350)
    (by simpa using stage2_fetch base ntail_decode_0x1354) (by simpa using stage2_fetch base ntail_decode_0x1358)
    (by simpa using stage2_fetch base ntail_decode_0x135c) (by simpa using stage2_fetch base ntail_decode_0x1360)
    (by simpa using stage2_fetch base ntail_decode_0x1364) (by simpa using stage2_fetch base ntail_decode_0x1368)
    (by simpa using stage2_fetch base ntail_decode_0x136c) (by simpa using stage2_fetch base ntail_decode_0x1370)
    (by simpa using stage2_fetch base ntail_decode_0x1374) (by simpa using stage2_fetch base ntail_decode_0x1378)
    (by simpa using stage2_fetch base ntail_decode_0x137c) (by simpa using stage2_fetch base ntail_decode_0x1380)
    (by simp [BitVec.add_assoc]) (by simp [BitVec.add_assoc]) hrd hx12 hx hx14 hx13 hfail hgen ?_
  simpa using hnum

end SimdJson.Stage2
