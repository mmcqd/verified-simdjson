import SimdJson.Exe.ReadPhase.Defs

/-!
# Read phase: after the `read`

From `cmp x0, #0` (`0x40`) with `x0 = r` bytes read, `x20 = len`, `x22 = z`, the four ways out:
end of input (`r = 0`, to `.Lexe_parse`), too large (to the `svc` of `.Lexe_exit` with
`x0 = 2`), buffer full (to `.Lexe_grow`), and read again (to `.Lexe_read`).
-/

namespace SimdJson.Exe.ReadPhase

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated

set_option linter.literalFetch false

theorem ofNat_ne_zero_of {r : Nat} (h0 : 0 < r) (h1 : r < 2 ^ 64) : BitVec.ofNat 64 r ≠ 0#64 := by
  intro h; have := congrArg BitVec.toNat h; simp at this; omega

theorem shr31_eq {len r : Nat} (h : len + r < 2 ^ 31) :
    (BitVec.ofNat 64 len + BitVec.ofNat 64 r) >>> 31 = 0#64 := by
  rw [← BitVec.ofNat_add]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem shr31_ne {len r : Nat} (h : 2 ^ 31 ≤ len + r) (h' : len + r < 2 ^ 33) :
    (BitVec.ofNat 64 len + BitVec.ofNat 64 r) >>> 31 ≠ 0#64 := by
  rw [← BitVec.ofNat_add]; intro he
  have := congrArg BitVec.toNat he
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this; omega

/-- End of input. -/
theorem after_parse_spec (s : State) (P : SepProp)
    (hpc : s.pc = 0x400040#64) (hrun : s.status = .Running) (hx0 : s.readReg64 .x0 = 0#64) :
    SepWP exeProgram 0x400068#64 s P (fun sf Pf => Pf = P ∧ Keeps s sf ∧
      sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
      sf.readReg64 .x22 = s.readReg64 .x22) := by
  have hf0 := rp_fetch (pc := 0x400040#64) rp_decode_0x40
  have hf1 := rp_fetch (pc := 0x400044#64) rp_decode_0x44
  have hf2 := rp_fetch (pc := 0x400048#64) rp_decode_0x48
  wp_step
  wp_step
  wp_step
  refine SepWP.done (by simp) (by simp [hrun]) ⟨rfl, ?_⟩
  simp [Keeps]

/-- 2 GiB or more: to the `svc` of `.Lexe_exit`, with `x0 = 2`. -/
theorem after_large_spec (s : State) (P : SepProp) (r len : Nat)
    (hpc : s.pc = 0x400040#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 r) (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 len)
    (hr : 0 < r) (hr' : r ≤ 2 ^ 20) (hl : 2 ^ 31 ≤ len + r) (hl' : len + r < 2 ^ 33) :
    SepWP exeProgram 0x400154#64 s P (fun sf Pf => Pf = P ∧ Keeps s sf ∧
      sf.readReg64 .x0 = 2#64 ∧ sf.readReg64 .x8 = 94#64) := by
  have hf0 := rp_fetch (pc := 0x400040#64) rp_decode_0x40
  have hf1 := rp_fetch (pc := 0x400044#64) rp_decode_0x44
  have hf2 := rp_fetch (pc := 0x400048#64) rp_decode_0x48
  have hf3 := rp_fetch (pc := 0x40004c#64) rp_decode_0x4c
  have hf4 := rp_fetch (pc := 0x400050#64) rp_decode_0x50
  have hf5 := rp_fetch (pc := 0x400054#64) rp_decode_0x54
  have hf6 := rp_fetch (pc := 0x40013c#64) rp_decode_0x13c
  have hf7 := rp_fetch (pc := 0x400140#64) rp_decode_0x140
  have hf8 := rp_fetch (pc := 0x400150#64) rp_decode_0x150
  have hne := ofNat_ne_zero_of (r := r) hr (by omega)
  have hsh := shr31_ne hl hl'
  wp_step
  wp_step
  wp_step
  rw [if_neg (by simpa using hne)]
  wp_step
  wp_step
  wp_step
  rw [if_pos (by simpa using hsh)]
  wp_step
  wp_step
  wp_step
  refine SepWP.done (by simp) (by simp [hrun]) ⟨rfl, ?_⟩
  simp [Keeps]

/-- The buffer is full: to `.Lexe_grow`. -/
theorem after_grow_spec (s : State) (P : SepProp) (r len z : Nat)
    (hpc : s.pc = 0x400040#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 r) (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 .x22 = BitVec.ofNat 64 z)
    (hr : 0 < r) (hr' : r ≤ 2 ^ 20) (hl : len + r < 2 ^ 31) (hz : z ≤ len + r + 64)
    (hz' : z < 2 ^ 33) :
    SepWP exeProgram 0x40001c#64 s P (fun sf Pf => Pf = P ∧ Keeps s sf ∧
      sf.readReg64 .x19 = s.readReg64 .x19 ∧
      sf.readReg64 .x20 = BitVec.ofNat 64 (len + r) ∧
      sf.readReg64 .x22 = s.readReg64 .x22) := by
  have hf0 := rp_fetch (pc := 0x400040#64) rp_decode_0x40
  have hf1 := rp_fetch (pc := 0x400044#64) rp_decode_0x44
  have hf2 := rp_fetch (pc := 0x400048#64) rp_decode_0x48
  have hf3 := rp_fetch (pc := 0x40004c#64) rp_decode_0x4c
  have hf4 := rp_fetch (pc := 0x400050#64) rp_decode_0x50
  have hf5 := rp_fetch (pc := 0x400054#64) rp_decode_0x54
  have hf6 := rp_fetch (pc := 0x400058#64) rp_decode_0x58
  have hf7 := rp_fetch (pc := 0x40005c#64) rp_decode_0x5c
  have hf8 := rp_fetch (pc := 0x400060#64) rp_decode_0x60
  have hne := ofNat_ne_zero_of (r := r) hr (by omega)
  have hsh := shr31_eq hl
  wp_step
  wp_step
  wp_step
  rw [if_neg (by simpa using hne)]
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  have hule : (BitVec.ofNat 64 z).ule (BitVec.ofNat 64 len + BitVec.ofNat 64 r + 64#64) = true := by
    simp [BitVec.ule]; omega
  rw [if_pos (by simp [hule])]
  refine SepWP.done (by simp) (by simp [hrun]) ⟨rfl, ?_⟩
  simp [Keeps, BitVec.ofNat_add]

/-- Room left: back to `.Lexe_read`. -/
theorem after_read_spec (s : State) (P : SepProp) (r len z : Nat)
    (hpc : s.pc = 0x400040#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 r) (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 .x22 = BitVec.ofNat 64 z)
    (hr : 0 < r) (hr' : r ≤ 2 ^ 20) (hl : len + r < 2 ^ 31) (hz : len + r + 64 < z)
    (hz' : z < 2 ^ 33) :
    SepWP exeProgram 0x400028#64 s P (fun sf Pf => Pf = P ∧ Keeps s sf ∧
      sf.readReg64 .x19 = s.readReg64 .x19 ∧
      sf.readReg64 .x20 = BitVec.ofNat 64 (len + r) ∧
      sf.readReg64 .x22 = s.readReg64 .x22) := by
  have hf0 := rp_fetch (pc := 0x400040#64) rp_decode_0x40
  have hf1 := rp_fetch (pc := 0x400044#64) rp_decode_0x44
  have hf2 := rp_fetch (pc := 0x400048#64) rp_decode_0x48
  have hf3 := rp_fetch (pc := 0x40004c#64) rp_decode_0x4c
  have hf4 := rp_fetch (pc := 0x400050#64) rp_decode_0x50
  have hf5 := rp_fetch (pc := 0x400054#64) rp_decode_0x54
  have hf6 := rp_fetch (pc := 0x400058#64) rp_decode_0x58
  have hf7 := rp_fetch (pc := 0x40005c#64) rp_decode_0x5c
  have hf8 := rp_fetch (pc := 0x400060#64) rp_decode_0x60
  have hf9 := rp_fetch (pc := 0x400064#64) rp_decode_0x64
  have hne := ofNat_ne_zero_of (r := r) hr (by omega)
  have hsh := shr31_eq hl
  wp_step
  wp_step
  wp_step
  rw [if_neg (by simpa using hne)]
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  have hule : (BitVec.ofNat 64 z).ule (BitVec.ofNat 64 len + BitVec.ofNat 64 r + 64#64) = false := by
    simp [BitVec.ule]; omega
  rw [if_neg (by simp [hule])]
  wp_step
  refine SepWP.done (by simp) (by simp [hrun]) ⟨rfl, ?_⟩
  simp [Keeps, BitVec.ofNat_add]

end SimdJson.Exe.ReadPhase
