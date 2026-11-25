import ProofLib.GenDecodes
import ProofLib.SepLogic.SymBlock.Tactic
import ProofLib.SepLogic.LoopTactics
import SimdJson.Proofs.Stage1Math
import SimdJson.Proofs.NeonSteps
import SimdJson.Proofs.Stage1Prog
import SimdJson.Proofs.Stage1Consts
import SimdJson.Proofs.Stage1Frame
import SimdJson.Proofs.Stage1Ring
import SimdJson.Generated.Stage1Labels

/-!
# Stage 1A machine code of the 3-mode kernel = `stage1BlockStep`

Machine-code `SepWP` proofs of the Stage 1A blocks of `_simdjson_stage1_lut` (`asm/stage1.S`):

1. `nobs_cls_dispatch_spec`: Mode 0 `.Lprocess_nobs` (`0x1a8`) nibble split, class vectors and
   the non-ASCII / backslash dispatch (to `.Lnobs_2mask` `0x21c`, or via `.Lnobs_slow` `0x54c`
   to `.Lbs_3mask` `0xc5c` or `.Lenter_utf8_nobs` `0x5bc`).
2. `nobs_2mask_ring_spec`: Mode 0 2-mask Stage 1A + ring swap (`0x21c → 0x2d8`).
3. `utf8_2mask_ring_spec`: Mode 2 2-mask Stage 1A + ring swap (`0x744 → 0x7fc`).
4. `bs_cls_spec`: Mode 1 class vectors (`.Lbs_after_nibbles` `0xc2c → .Lbs_3mask` `0xc5c`).
5. `bs_3mask_ring_spec`: Mode 1 3-mask Stage 1A + ring swap (`0xc5c → 0xd8c`).
-/

namespace SimdJson.Proofs.Stage1AAsm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated SimdJson.Spec
open SimdJson.Proofs.Stage1Math SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.Stage1Consts
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)
open SimdJson.Proofs.Stage1Ring (ringMem ringRest ringSet ringMem_focus ringMem_unfocus
  ringIdx_advance)

set_option linter.literalFetch false

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0x1a8 → 0x218, 0x21c → 0x2d4]

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0x54c → 0x5b8, 0x744 → 0x7f8]

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0xc2c → 0xd88]

/-! ## Register-frame vocabulary -/

/-- GPRs that every 2-mask tail (including ring swap) leaves untouched:
    `x0`, `x1`, `x2`, `x18..x20`, `x24..x30`. (`x21..x23` are only rewritten by the scalar tail.) -/
def keptGprs : List Reg :=
  [.x0, .x1, .x2, .x18, .x19, .x20, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- `keptGprs` without `x26` (for Mode 0 `.Lnobs_2mask`, which post-increments `x26 += 8`). -/
def keptGprsNo26 : List Reg :=
  [.x0, .x1, .x2, .x18, .x19, .x20, .x24, .x25, .x27, .x28, .x29, .x30]

/-- `keptGprs` without `x19`, `x26` (for Mode 1 `.Lbs_3mask`, which updates streak `x19` and `x26 += 8`). -/
def keptGprsBs : List Reg :=
  [.x0, .x1, .x2, .x18, .x20, .x24, .x25, .x27, .x28, .x29, .x30]

/-- `keptGprs` plus the carried scanner state `x21..x23`. -/
def keptGprsS : List Reg :=
  [.x0, .x1, .x2, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- SIMD registers that every Stage 1A block leaves untouched: `v8..v15` and `v24..v31`. -/
def keptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

theorem commonConstGprs_sub : ∀ r ∈ commonConstGprs, r ∈ keptGprs := by
  intro r hr
  simp only [commonConstGprs, keptGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem commonConstGprs_sub_no26 : ∀ r ∈ commonConstGprs, r ∈ keptGprsNo26 := by
  intro r hr
  simp only [commonConstGprs, keptGprsNo26, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem commonConstGprs_sub_bs : ∀ r ∈ commonConstGprs, r ∈ keptGprsBs := by
  intro r hr
  simp only [commonConstGprs, keptGprsBs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem keptGprs_sub : ∀ r ∈ keptGprs, r ∈ keptGprsS := by
  intro r hr
  simp only [keptGprsS, keptGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem keptGprsNo26_sub : ∀ r ∈ keptGprsNo26, r ∈ keptGprs := by
  intro r hr
  simp only [keptGprsNo26, keptGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem keptGprsBs_sub : ∀ r ∈ keptGprsBs, r ∈ keptGprsS := by
  intro r hr
  simp only [keptGprsBs, keptGprsS, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem commonConstVregs_sub : ∀ i ∈ commonConstVregs, i ∈ keptVregs := by decide

/-! ## The ring swap -/

/-- The ring swap at the end of every Stage 1A
    (`ldr x14, [sp, x16]; str x10, [sp, x16]; add x16, x16, #8; and x16, x16, #24; mov x10, x14`),
    from `pc` to `pc + 0x14`, for any program holding these five words at `pc`. -/
theorem ring_swap_gen (prog : Program) (pc : BitVec 64) (s : State) (F : SepProp)
    (spv : BitVec 64) (r : Fin 4 → BitVec 64) (n : Nat) (m : BitVec 64)
    (hf0 : prog.fetch pc = some (Instr.ldr RegWidth.W64 MemWidth.X64 false (Reg.gpr 14#5)
        (AddrMode.RegOffset Reg.sp (Reg.gpr 16#5) ExtendType.UXTX 0)))
    (hf1 : prog.fetch (pc + 4#64) = some (Instr.str MemWidth.X64 (Reg.gpr 10#5)
        (AddrMode.RegOffset Reg.sp (Reg.gpr 16#5) ExtendType.UXTX 0)))
    (hf2 : prog.fetch (pc + 8#64) = some
        (Instr.addSubImm RegWidth.W64 AddSubOp.ADD (Reg.gpr 16#5) (Reg.gpr 16#5) (8#12) false))
    (hf3 : prog.fetch (pc + 12#64) = some
        (Instr.logicalImm RegWidth.W64 LogicalOp.AND (Reg.gpr 16#5) (Reg.gpr 16#5) 24#64))
    (hf4 : prog.fetch (pc + 16#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
        (Reg.gpr 10#5) Reg.xzr (Reg.gpr 14#5) ShiftType.LSL 0))
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hx16 : s.readReg64 .x16 = BitVec.ofNat 64 (8 * (n % 4)))
    (hx10 : s.readReg64 .x10 = m) :
    SepWP prog (pc + 20#64) s (ringMem spv r ∗ F)
      (sepPost (fun sf => sf.readReg64 .x10 = r ⟨n % 4, by omega⟩ ∧
          sf.readReg64 .x14 = r ⟨n % 4, by omega⟩ ∧
          sf.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + 1) % 4)) ∧
          sf.sp = s.sp ∧ sf.pstate = s.pstate ∧
          GprsEq keptGprsS s sf ∧ VregsEq keptVregs s sf)
        (ringMem spv (ringSet r ⟨n % 4, by omega⟩ m) ∗ F)) := by
  rw [ringMem_focus spv r ⟨n % 4, by omega⟩, ← ringMem_unfocus spv r ⟨n % 4, by omega⟩ m,
    ← ringIdx_advance]
  generalize BitVec.ofNat 64 (8 * (n % 4)) = off at *
  subst hx10
  simp only [GprsEq, VregsEq, keptGprsS, keptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

/-! ## NEON step wrappers -/

section Steps

variable {prog : Program} {tgt : BitVec 64} {s : State} {P : SepProp}
  {post : State → SepProp → Prop} {pc pc' : BitVec 64}

/-- `fmov xd, dn` at an arbitrary `pc`. -/
theorem h_fmovXD {rn rd : BitVec 5} (r : Reg) {a : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec true 1#2 0#2 6#3 rn rd))
    (hr : Reg.fromZRBits rd = r) (hn : s.readVReg128 rn = a) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeReg64 r (lane64 a 0)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hr hn hpc'; exact step_fmovXD hpc hrun hfetch rfl hnext

/-- `fmov wd, sn` at an arbitrary `pc`. -/
theorem h_fmovWS {rn rd : BitVec 5} (r : Reg) {a : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec false 0#2 0#2 6#3 rn rd))
    (hr : Reg.fromZRBits rd = r) (hn : s.readVReg128 rn = a) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeReg64 r ((lane32 a 0).zeroExtend 64)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hr hn hpc'; exact step_fmovWS hpc hrun hfetch rfl hnext

/-- `mov xd, vn.d[1]` at an arbitrary `pc`. -/
theorem h_umovD1 {rn rd : BitVec 5} (r : Reg) {a : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdInsDup true false 0b11000#5 0b0111#4 rn rd))
    (hr : Reg.fromZRBits rd = r) (hn : s.readVReg128 rn = a) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeReg64 r (lane64 a 1)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hr hn hpc'; exact step_umovD1 hpc hrun hfetch rfl hnext

/-- `fmov dd, xn` at an arbitrary `pc`. -/
theorem h_fmovDX {rn rd : BitVec 5} (r : Reg) {x : BitVec 64}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.fmovGprVec true 1#2 0#2 7#3 rn rd))
    (hr : Reg.fromZRBits rn = r) (hx : s.readReg64 r = x) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (x.zeroExtend 128)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hr hx hpc'; exact step_fmovDX hpc hrun hfetch rfl hnext

/-- `pmull.1q vd, vn, vm` at an arbitrary `pc`. -/
theorem h_pmull1q {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.simdPmull false true rm rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog tgt ((s.writeVReg128 rd (evalPmull false true a b)).setPC pc') P post) :
    SepWP prog tgt s P post := by
  subst hn hm hpc'; exact step_pmull1q hpc hrun hfetch rfl hnext

end Steps

theorem state_setPC_self {s : State} {p : BitVec 64} (h : s.pc = p) : s = s.setPC p := by
  subst h; cases s; rfl

theorem n_and16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 0#2 rm 0b00011#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (a &&& b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_and16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_orr16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 2#2 rm 0b00011#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (a ||| b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_orr16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

/-- `mov.16b vd, vn` (encoded as `orr.16b vd, vn, vn`), simplifying `a ||| a = a`. -/

theorem n_mov16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 2#2 rn 0b00011#5 rn rd))
    (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd a).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hk
  refine step_orr16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  show ((s.writeVReg128 rd (s.readVReg128 rn ||| s.readVReg128 rn)).setPC _) = _
  rw [BitVec.or_self]

theorem n_tbl16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdTbl true rm 0#2 false rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (tbl16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_tbl16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_ushr16_4
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdImmShift true true 0b0001#4 0b100#3 0b00000#5 rn rd))
    (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (ushr16_4 a)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hk
  refine step_ushr16_4 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_movi16b
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {immb : BitVec 3} {rn rd : BitVec 5}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdImmShift true false 0#4 immb 0b11100#5 rn rd))
    (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (splat8 (immb ++ rn))).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hk
  refine step_movi16b (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_movi4s
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {immb : BitVec 3} {rn rd : BitVec 5}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdImmShift true false 0#4 immb 0b00000#5 rn rd))
    (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (splat32 ((immb ++ rn).zeroExtend 32))).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hk
  refine step_movi4s (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_fmovXD
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.fmovGprVec true 1#2 0#2 6#3 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) (lane64 a 0)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_fmovXD (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

theorem n_umovD1
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup true false 0b11000#5 0b0111#4 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) (lane64 a 1)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_umovD1 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

theorem n_cmtst16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 0#2 rm 0b10001#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (cmtst16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_cmtst16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_addp16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 0#2 rm 0b10111#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (addp16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_addp16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

local syntax "nstep2 " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstep2 $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption)
        (by wp_norm_lhs) (by wp_norm_lhs) (by decide) ?_)

local syntax "nstep1 " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstep1 $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption)
        (by wp_norm_lhs) (by decide) ?_)

local syntax "nstep0 " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstep0 $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption)
        (by decide) ?_)

local syntax "nstepR " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstepR $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption) rfl
        (by wp_norm_lhs) (by decide) ?_)


/-- Closes `p + a + 4#64 = p + b` for literal offsets. -/
local macro "pc4" : tactic => `(tactic| (rw [BitVec.add_assoc]; rfl))

/-! ## The scalar tails -/

private theorem pmull_prefixXor (x : BitVec 64) :
    lane64 (polyMul 64 x 0xffffffffffffffff#64) 0 = prefixXor x := by
  rw [lane64_zero]; exact polyMul_allOnes_eq_prefixXor x

/-- `stage1BlockMath2Mask` with the two class bitmasks abstracted. -/
def blockCore2 (m0 m1 : BitVec 64) (st0 : Stage1State) : BitVec 64 × Stage1State :=
  let op    := m0 &&& m1
  let realQ := m1 &&& ~~~m0
  let (inStr, nextInStr) := computeInString realQ st0.inString
  let scalarMask   := ~~~(inStr ||| realQ ||| m0)
  let prevScalar   := if st0.prevWasScalar then 1#64 else 0#64
  let scalarStarts := scalarMask &&& ~~~((scalarMask <<< 1) ||| prevScalar)
  let nextScalar   := scalarMask.getLsbD 63
  let mask         := (op &&& ~~~inStr) ||| realQ ||| scalarStarts
  (mask, { escaped := false, inString := nextInStr, prevWasScalar := nextScalar })

theorem stage1BlockMath2Mask_eq_blockCore2 (bytes : Fin 64 → UInt8) (st0 : Stage1State) :
    stage1BlockMath2Mask bytes st0 =
      blockCore2 (packBits64 (fun i => clsM0 (bytes i).toBitVec))
        (packBits64 (fun i => clsM1Nobs (bytes i).toBitVec)) st0 := rfl

/-- The 2-mask scalar tail (`fmov x6, d4` … `orr x10, x10, x9`, 18 words), shared by Mode 0
    (`0x27c`) and Mode 2 (`0x7a0`): from the two class bitmasks in `v4` to the structural mask
    in `x10` and the next carried `x22` / `x23`. -/
theorem tail2_gen (prog : Program) (pc : BitVec 64) (s : State) (P : SepProp)
    (m0 m1 : BitVec 64) (st : Stage1State)
    (hf0 : prog.fetch pc = some (Instr.fmovGprVec true 1#2 0#2 6#3 4#5 6#5))
    (hf1 : prog.fetch (pc + 4#64) = some (Instr.simdInsDup true false 24#5 7#4 4#5 14#5))
    (hf2 : prog.fetch (pc + 8#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.AND
      (Reg.gpr 5#5) (Reg.gpr 6#5) (Reg.gpr 14#5) ShiftType.LSL 0))
    (hf3 : prog.fetch (pc + 12#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.BIC
      (Reg.gpr 3#5) (Reg.gpr 14#5) (Reg.gpr 6#5) ShiftType.LSL 0))
    (hf4 : prog.fetch (pc + 16#64) = some (Instr.fmovGprVec true 1#2 0#2 7#3 3#5 0#5))
    (hf5 : prog.fetch (pc + 20#64) = some (Instr.simdPmull false true 31#5 0#5 0#5))
    (hf6 : prog.fetch (pc + 24#64) = some (Instr.fmovGprVec true 1#2 0#2 6#3 0#5 7#5))
    (hf7 : prog.fetch (pc + 28#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.EOR
      (Reg.gpr 7#5) (Reg.gpr 7#5) (Reg.gpr 22#5) ShiftType.LSL 0))
    (hf8 : prog.fetch (pc + 32#64) = some (Instr.bitfield RegWidth.W64 BitfieldOp.SBFM
      (Reg.gpr 22#5) (Reg.gpr 7#5) 63 63))
    (hf9 : prog.fetch (pc + 36#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 8#5) (Reg.gpr 7#5) (Reg.gpr 3#5) ShiftType.LSL 0))
    (hf10 : prog.fetch (pc + 40#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 8#5) (Reg.gpr 8#5) (Reg.gpr 6#5) ShiftType.LSL 0))
    (hf11 : prog.fetch (pc + 44#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORN
      (Reg.gpr 8#5) Reg.xzr (Reg.gpr 8#5) ShiftType.LSL 0))
    (hf12 : prog.fetch (pc + 48#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 9#5) (Reg.gpr 23#5) (Reg.gpr 8#5) ShiftType.LSL 1))
    (hf13 : prog.fetch (pc + 52#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.BIC
      (Reg.gpr 9#5) (Reg.gpr 8#5) (Reg.gpr 9#5) ShiftType.LSL 0))
    (hf14 : prog.fetch (pc + 56#64) = some (Instr.bitfield RegWidth.W64 BitfieldOp.UBFM
      (Reg.gpr 23#5) (Reg.gpr 8#5) 63 63))
    (hf15 : prog.fetch (pc + 60#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.BIC
      (Reg.gpr 10#5) (Reg.gpr 5#5) (Reg.gpr 7#5) ShiftType.LSL 0))
    (hf16 : prog.fetch (pc + 64#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 10#5) (Reg.gpr 10#5) (Reg.gpr 3#5) ShiftType.LSL 0))
    (hf17 : prog.fetch (pc + 68#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 10#5) (Reg.gpr 10#5) (Reg.gpr 9#5) ShiftType.LSL 0))
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hv4lo : lane64 (s.readVReg128 4#5) 0 = m0) (hv4hi : lane64 (s.readVReg128 4#5) 1 = m1)
    (hx22 : s.readReg64 .x22 = encInStr st.inString)
    (hx23 : s.readReg64 .x23 = encScalar st.prevWasScalar)
    (hv31 : s.readVReg128 31#5 = (0xffffffffffffffff#64).zeroExtend 128) :
    SepWP prog (pc + 72#64) s P
      (sepPost (fun sf =>
        sf.readReg64 .x10 = (blockCore2 m0 m1 st).1 ∧
        sf.readReg64 .x22 = encInStr (blockCore2 m0 m1 st).2.inString ∧
        sf.readReg64 .x23 = encScalar (blockCore2 m0 m1 st).2.prevWasScalar ∧
        sf.readReg64 .x16 = s.readReg64 .x16 ∧ sf.readReg64 .x21 = s.readReg64 .x21 ∧
        sf.sp = s.sp ∧ GprsEq keptGprs s sf ∧ VregsEq keptVregs s sf) P) := by
  simp only [GprsEq, VregsEq, keptGprs, keptVregs, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine h_fmovXD (.gpr 6#5) (pc' := pc + 4#64) hpc hrun hf0 rfl rfl rfl ?_
  refine h_umovD1 (.gpr 14#5) (pc' := pc + 8#64) (by wp_norm_lhs) (by wp_norm_lhs) hf1 rfl
    (by wp_norm_lhs) (by pc4) ?_
  sym_block
  refine h_fmovDX (.gpr 3#5) (pc' := pc + 20#64) (by wp_norm_lhs) (by wp_norm_lhs) hf4 rfl
    (by wp_norm_lhs) (by pc4) ?_
  refine h_pmull1q (pc' := pc + 24#64) (by wp_norm_lhs) (by wp_norm_lhs) hf5
    (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine h_fmovXD (.gpr 7#5) (pc' := pc + 28#64) (by wp_norm_lhs) (by wp_norm_lhs) hf6 rfl
    (by wp_norm_lhs) (by pc4) ?_
  rw [pmull_prefixXor]
  simp only [hv4lo, hv4hi]
  sym_block
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?_, ?_, ?_, ?_⟩, Entails.refl _⟩
  all_goals try refine Eq.trans (b := ?_) (by wp_norm_lhs) ?_
  · simp only [blockCore2, computeInString, prefixXor, encInStr, encScalar]
    bv_decide
  · simp only [blockCore2, computeInString, prefixXor, encInStr]
    bv_decide
  · simp only [blockCore2, computeInString, prefixXor, encInStr, encScalar]
    bv_decide
  · repeat' apply And.intro
    all_goals wp_norm_goal

/-- The 2-mask scalar tail followed by the ring swap (23 words, `pc → pc + 0x5c`). -/
theorem tail2_ring_gen (prog : Program) (pc : BitVec 64) (s : State) (F : SepProp)
    (spv : BitVec 64) (r : Fin 4 → BitVec 64) (n : Nat) (m0 m1 : BitVec 64) (st : Stage1State)
    (hf0 : prog.fetch pc = some (Instr.fmovGprVec true 1#2 0#2 6#3 4#5 6#5))
    (hf1 : prog.fetch (pc + 4#64) = some (Instr.simdInsDup true false 24#5 7#4 4#5 14#5))
    (hf2 : prog.fetch (pc + 8#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.AND
      (Reg.gpr 5#5) (Reg.gpr 6#5) (Reg.gpr 14#5) ShiftType.LSL 0))
    (hf3 : prog.fetch (pc + 12#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.BIC
      (Reg.gpr 3#5) (Reg.gpr 14#5) (Reg.gpr 6#5) ShiftType.LSL 0))
    (hf4 : prog.fetch (pc + 16#64) = some (Instr.fmovGprVec true 1#2 0#2 7#3 3#5 0#5))
    (hf5 : prog.fetch (pc + 20#64) = some (Instr.simdPmull false true 31#5 0#5 0#5))
    (hf6 : prog.fetch (pc + 24#64) = some (Instr.fmovGprVec true 1#2 0#2 6#3 0#5 7#5))
    (hf7 : prog.fetch (pc + 28#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.EOR
      (Reg.gpr 7#5) (Reg.gpr 7#5) (Reg.gpr 22#5) ShiftType.LSL 0))
    (hf8 : prog.fetch (pc + 32#64) = some (Instr.bitfield RegWidth.W64 BitfieldOp.SBFM
      (Reg.gpr 22#5) (Reg.gpr 7#5) 63 63))
    (hf9 : prog.fetch (pc + 36#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 8#5) (Reg.gpr 7#5) (Reg.gpr 3#5) ShiftType.LSL 0))
    (hf10 : prog.fetch (pc + 40#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 8#5) (Reg.gpr 8#5) (Reg.gpr 6#5) ShiftType.LSL 0))
    (hf11 : prog.fetch (pc + 44#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORN
      (Reg.gpr 8#5) Reg.xzr (Reg.gpr 8#5) ShiftType.LSL 0))
    (hf12 : prog.fetch (pc + 48#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 9#5) (Reg.gpr 23#5) (Reg.gpr 8#5) ShiftType.LSL 1))
    (hf13 : prog.fetch (pc + 52#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.BIC
      (Reg.gpr 9#5) (Reg.gpr 8#5) (Reg.gpr 9#5) ShiftType.LSL 0))
    (hf14 : prog.fetch (pc + 56#64) = some (Instr.bitfield RegWidth.W64 BitfieldOp.UBFM
      (Reg.gpr 23#5) (Reg.gpr 8#5) 63 63))
    (hf15 : prog.fetch (pc + 60#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.BIC
      (Reg.gpr 10#5) (Reg.gpr 5#5) (Reg.gpr 7#5) ShiftType.LSL 0))
    (hf16 : prog.fetch (pc + 64#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 10#5) (Reg.gpr 10#5) (Reg.gpr 3#5) ShiftType.LSL 0))
    (hf17 : prog.fetch (pc + 68#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 10#5) (Reg.gpr 10#5) (Reg.gpr 9#5) ShiftType.LSL 0))
    (hf18 : prog.fetch (pc + 72#64) = some (Instr.ldr RegWidth.W64 MemWidth.X64 false
      (Reg.gpr 14#5) (AddrMode.RegOffset Reg.sp (Reg.gpr 16#5) ExtendType.UXTX 0)))
    (hf19 : prog.fetch (pc + 76#64) = some (Instr.str MemWidth.X64 (Reg.gpr 10#5)
      (AddrMode.RegOffset Reg.sp (Reg.gpr 16#5) ExtendType.UXTX 0)))
    (hf20 : prog.fetch (pc + 80#64) = some
      (Instr.addSubImm RegWidth.W64 AddSubOp.ADD (Reg.gpr 16#5) (Reg.gpr 16#5) (8#12) false))
    (hf21 : prog.fetch (pc + 84#64) = some
      (Instr.logicalImm RegWidth.W64 LogicalOp.AND (Reg.gpr 16#5) (Reg.gpr 16#5) 24#64))
    (hf22 : prog.fetch (pc + 88#64) = some (Instr.logicalShift RegWidth.W64 LogicalOp.ORR
      (Reg.gpr 10#5) Reg.xzr (Reg.gpr 14#5) ShiftType.LSL 0))
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hv4lo : lane64 (s.readVReg128 4#5) 0 = m0) (hv4hi : lane64 (s.readVReg128 4#5) 1 = m1)
    (hx22 : s.readReg64 .x22 = encInStr st.inString)
    (hx23 : s.readReg64 .x23 = encScalar st.prevWasScalar)
    (hv31 : s.readVReg128 31#5 = (0xffffffffffffffff#64).zeroExtend 128)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hx16 : s.readReg64 .x16 = BitVec.ofNat 64 (8 * (n % 4))) :
    SepWP prog (pc + 92#64) s (ringMem spv r ∗ F)
      (sepPost (fun sf =>
        sf.readReg64 .x10 = r ⟨n % 4, by omega⟩ ∧
        sf.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + 1) % 4)) ∧
        sf.readReg64 .x21 = s.readReg64 .x21 ∧
        sf.readReg64 .x22 = encInStr (blockCore2 m0 m1 st).2.inString ∧
        sf.readReg64 .x23 = encScalar (blockCore2 m0 m1 st).2.prevWasScalar ∧
        sf.sp = s.sp ∧ GprsEq keptGprs s sf ∧ VregsEq keptVregs s sf)
        (ringMem spv (ringSet r ⟨n % 4, by omega⟩ (blockCore2 m0 m1 st).1) ∗ F)) := by
  refine SepWP.seq (tail2_gen prog pc s _ m0 m1 st hf0 hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10
    hf11 hf12 hf13 hf14 hf15 hf16 hf17 hpc hrun hv4lo hv4hi hx22 hx23 hv31) ?_
  intro sm Pm hpcm hrunm ⟨⟨m10, m22, m23, m16, m21, msp, mg, mv⟩, hentm⟩
  refine SepWP.weaken_pre hentm ?_
  have hsw := ring_swap_gen prog (pc + 72#64) sm F spv r n (blockCore2 m0 m1 st).1 hf18
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hf19)
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hf20)
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hf21)
    (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using hf22)
    hpcm hrunm (msp.trans hsp) halign (m16.trans hx16) m10
  rw [show pc + 72#64 + 20#64 = pc + 92#64 by rw [BitVec.add_assoc]; rfl] at hsw
  refine SepWP.mono hsw ?_
  intro sf Pf _ _ ⟨⟨f10, _, f16, fsp, _, fg, fv⟩, hentf⟩
  exact ⟨⟨f10, f16, (fg .x21 (by simp [keptGprsS])).trans m21,
    (fg .x22 (by simp [keptGprsS])).trans m22, (fg .x23 (by simp [keptGprsS])).trans m23,
    fsp.trans msp, mg.trans (fg.mono keptGprs_sub), mv.trans fv⟩, hentf⟩

/-! ## The movemask trees -/

/-- `addp` tree over the four `cmtst #k` compare results of `c0..c3` (masked by `v24`). -/
def mmVec (k : BitVec 8) (c0 c1 c2 c3 : BitVec 128) : BitVec 128 :=
  addp16 (addp16 (cmtst16 c0 (splat8 k) &&& bitMaskVec) (cmtst16 c1 (splat8 k) &&& bitMaskVec))
    (addp16 (cmtst16 c2 (splat8 k) &&& bitMaskVec) (cmtst16 c3 (splat8 k) &&& bitMaskVec))

/-- The 2-mask `v4`: lane 0 is `M0` (`cmtst #0x1f`), lane 1 is `M1` (`cmtst #0x3c`). -/
def mask2Vec (c0 c1 c2 c3 : BitVec 128) : BitVec 128 :=
  addp16 (mmVec 0x1f#8 c0 c1 c2 c3) (mmVec 0x3c#8 c0 c1 c2 c3)

/-- The 3-mask `v4`: lane 0 is `M0` (`cmtst #0x1f`), lane 1 is `M1` (`cmtst #0x5c`). -/
def mask01Vec (c0 c1 c2 c3 : BitVec 128) : BitVec 128 :=
  addp16 (mmVec 0x1f#8 c0 c1 c2 c3) (mmVec 0x5c#8 c0 c1 c2 c3)

/-- The 3-mask `v20`: lane 0 is `M2` (`cmtst #0x60`). -/
def mask2VecM2 (c0 c1 c2 c3 : BitVec 128) : BitVec 128 :=
  addp16 (mmVec 0x60#8 c0 c1 c2 c3) (mmVec 0x60#8 c0 c1 c2 c3)

private theorem lane8_cmtst_clsN (c : BitVec 128) (k b : BitVec 8) (i : Fin 16)
    (hc : lane8 c i = dualNibbleClsNobs b) :
    lane8 (cmtst16 c (splat8 k)) i =
      if (dualNibbleClsNobs b &&& k) != 0#8 then 0xff#8 else 0#8 := by
  rw [lane8_cmtst16, lane8_splat8, hc]

private theorem lane8_cmtst_m0 (c : BitVec 128) (b : UInt8) (i : Fin 16)
    (hc : lane8 c i = dualNibbleClsNobs b.toBitVec) :
    lane8 (cmtst16 c (splat8 0x1f#8)) i = if clsM0 b.toBitVec then 0xff#8 else 0#8 := by
  rw [lane8_cmtst_clsN c _ _ i hc, (dualNibbleNobs_exact b).1]

private theorem lane8_cmtst_m1 (c : BitVec 128) (b : UInt8) (i : Fin 16)
    (hc : lane8 c i = dualNibbleClsNobs b.toBitVec) :
    lane8 (cmtst16 c (splat8 0x5c#8)) i = if clsM1 b.toBitVec then 0xff#8 else 0#8 := by
  rw [lane8_cmtst_clsN c _ _ i hc, (dualNibbleNobs_exact b).2.1]

private theorem lane8_cmtst_m2 (c : BitVec 128) (b : UInt8) (i : Fin 16)
    (hc : lane8 c i = dualNibbleClsNobs b.toBitVec) :
    lane8 (cmtst16 c (splat8 0x60#8)) i = if clsM2 b.toBitVec then 0xff#8 else 0#8 := by
  rw [lane8_cmtst_clsN c _ _ i hc, (dualNibbleNobs_exact b).2.2.1]

private theorem lane8_cmtst_m1n (c : BitVec 128) (b : UInt8) (i : Fin 16)
    (hc : lane8 c i = dualNibbleClsNobs b.toBitVec) :
    lane8 (cmtst16 c (splat8 0x3c#8)) i = if clsM1Nobs b.toBitVec then 0xff#8 else 0#8 :=
  lane8_cmtst_clsN c _ _ i hc

/-- The 2-mask movemask of the class vectors is `packBits64 clsM0` / `packBits64 clsM1Nobs`. -/
theorem mask2Vec_lanes (bytes : Fin 64 → UInt8) (c0 c1 c2 c3 : BitVec 128)
    (hc : ClsVecsNobs bytes c0 c1 c2 c3) :
    lane64 (mask2Vec c0 c1 c2 c3) 0 = packBits64 (fun i => clsM0 (bytes i).toBitVec) ∧
    lane64 (mask2Vec c0 c1 c2 c3) 1 = packBits64 (fun i => clsM1Nobs (bytes i).toBitVec) :=
  neon_movemask_bulk _ _ _ _ _ _ _ _ (fun i => clsM0 (bytes i).toBitVec)
    (fun i => clsM1Nobs (bytes i).toBitVec)
    (fun i => lane8_cmtst_m0 _ _ i (hc.c0 i)) (fun i => lane8_cmtst_m0 _ _ i (hc.c1 i))
    (fun i => lane8_cmtst_m0 _ _ i (hc.c2 i)) (fun i => lane8_cmtst_m0 _ _ i (hc.c3 i))
    (fun i => lane8_cmtst_m1n _ _ i (hc.c0 i)) (fun i => lane8_cmtst_m1n _ _ i (hc.c1 i))
    (fun i => lane8_cmtst_m1n _ _ i (hc.c2 i)) (fun i => lane8_cmtst_m1n _ _ i (hc.c3 i))

/-- The 3-mask movemasks of the class vectors are `packBits64 clsM0/1/2`. -/
theorem mask3Vec_lanes (bytes : Fin 64 → UInt8) (c0 c1 c2 c3 : BitVec 128)
    (hc : ClsVecsNobs bytes c0 c1 c2 c3) :
    lane64 (mask01Vec c0 c1 c2 c3) 0 = packBits64 (fun i => clsM0 (bytes i).toBitVec) ∧
    lane64 (mask01Vec c0 c1 c2 c3) 1 = packBits64 (fun i => clsM1 (bytes i).toBitVec) ∧
    lane64 (mask2VecM2 c0 c1 c2 c3) 0 = packBits64 (fun i => clsM2 (bytes i).toBitVec) :=
  ⟨(neon_movemask_bulk _ _ _ _ _ _ _ _ (fun i => clsM0 (bytes i).toBitVec)
    (fun i => clsM1 (bytes i).toBitVec)
    (fun i => lane8_cmtst_m0 _ _ i (hc.c0 i)) (fun i => lane8_cmtst_m0 _ _ i (hc.c1 i))
    (fun i => lane8_cmtst_m0 _ _ i (hc.c2 i)) (fun i => lane8_cmtst_m0 _ _ i (hc.c3 i))
    (fun i => lane8_cmtst_m1 _ _ i (hc.c0 i)) (fun i => lane8_cmtst_m1 _ _ i (hc.c1 i))
    (fun i => lane8_cmtst_m1 _ _ i (hc.c2 i)) (fun i => lane8_cmtst_m1 _ _ i (hc.c3 i))).1,
   (neon_movemask_bulk _ _ _ _ _ _ _ _ (fun i => clsM0 (bytes i).toBitVec)
    (fun i => clsM1 (bytes i).toBitVec)
    (fun i => lane8_cmtst_m0 _ _ i (hc.c0 i)) (fun i => lane8_cmtst_m0 _ _ i (hc.c1 i))
    (fun i => lane8_cmtst_m0 _ _ i (hc.c2 i)) (fun i => lane8_cmtst_m0 _ _ i (hc.c3 i))
    (fun i => lane8_cmtst_m1 _ _ i (hc.c0 i)) (fun i => lane8_cmtst_m1 _ _ i (hc.c1 i))
    (fun i => lane8_cmtst_m1 _ _ i (hc.c2 i)) (fun i => lane8_cmtst_m1 _ _ i (hc.c3 i))).2,
   neon_movemask_single _ _ _ _ (fun i => clsM2 (bytes i).toBitVec)
    (fun i => lane8_cmtst_m2 _ _ i (hc.c0 i)) (fun i => lane8_cmtst_m2 _ _ i (hc.c1 i))
    (fun i => lane8_cmtst_m2 _ _ i (hc.c2 i)) (fun i => lane8_cmtst_m2 _ _ i (hc.c3 i))⟩

/-! ## Mode 1 classification (`.Lbs_after_nibbles`) -/

/-- All general-purpose registers `x0..x30`. -/
def allGprs : List Reg :=
  [.x0, .x1, .x2, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x17, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- SIMD registers `v8..v31`. -/
def upperVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5,
   24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

theorem commonConstGprs_sub_all : ∀ r ∈ commonConstGprs, r ∈ allGprs := by
  intro r hr
  simp only [commonConstGprs, allGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem bs_cls_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.bs_after_nibbles) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_3mask) s P
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = tbl16 (s.readVReg128 27#5) (s.readVReg128 0#5) &&&
            tbl16 (s.readVReg128 26#5) (s.readVReg128 4#5) ∧
          sf.readVReg128 1#5 = tbl16 (s.readVReg128 27#5) (s.readVReg128 1#5) &&&
            tbl16 (s.readVReg128 26#5) (s.readVReg128 5#5) ∧
          sf.readVReg128 2#5 = tbl16 (s.readVReg128 27#5) (s.readVReg128 2#5) &&&
            tbl16 (s.readVReg128 26#5) (s.readVReg128 6#5) ∧
          sf.readVReg128 3#5 = tbl16 (s.readVReg128 27#5) (s.readVReg128 3#5) &&&
            tbl16 (s.readVReg128 26#5) (s.readVReg128 7#5) ∧
          sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq upperVregs s sf) P) := by
  change s.pc = base + 0xc2c#64 at hpc
  show SepWP _ (base + 0xc5c#64) _ _ _
  have := stage1_fetch base stage1_decode_0xc2c
  have := stage1_fetch base stage1_decode_0xc30
  have := stage1_fetch base stage1_decode_0xc34
  have := stage1_fetch base stage1_decode_0xc38
  have := stage1_fetch base stage1_decode_0xc3c
  have := stage1_fetch base stage1_decode_0xc40
  have := stage1_fetch base stage1_decode_0xc44
  have := stage1_fetch base stage1_decode_0xc48
  have := stage1_fetch base stage1_decode_0xc4c
  have := stage1_fetch base stage1_decode_0xc50
  have := stage1_fetch base stage1_decode_0xc54
  have := stage1_fetch base stage1_decode_0xc58
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allGprs, upperVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_tbl16 (base + 0xc2c#64) (base + 0xc30#64)
  nstep2 n_tbl16 (base + 0xc30#64) (base + 0xc34#64)
  nstep2 n_tbl16 (base + 0xc34#64) (base + 0xc38#64)
  nstep2 n_tbl16 (base + 0xc38#64) (base + 0xc3c#64)
  nstep2 n_tbl16 (base + 0xc3c#64) (base + 0xc40#64)
  nstep2 n_tbl16 (base + 0xc40#64) (base + 0xc44#64)
  nstep2 n_tbl16 (base + 0xc44#64) (base + 0xc48#64)
  nstep2 n_tbl16 (base + 0xc48#64) (base + 0xc4c#64)
  nstep2 n_and16 (base + 0xc4c#64) (base + 0xc50#64)
  nstep2 n_and16 (base + 0xc50#64) (base + 0xc54#64)
  nstep2 n_and16 (base + 0xc54#64) (base + 0xc58#64)
  nstep2 n_and16 (base + 0xc58#64) (base + 0xc5c#64)
  wp_done

/-- **Mode 1 classification** (`.Lbs_after_nibbles` `0xc2c` → `.Lbs_3mask` `0xc5c`):
    12 NEON instructions turn the nibble vectors `v0..v3` / `v4..v7` of `bytes` into the 3-mode
    class vectors `ClsVecsNobs bytes` in `v0..v3`. Only `v0..v7` are written: memory (`P`), `sp`,
    all GPRs `x0..x30` and `v8..v31` are preserved. -/
theorem bs_cls_spec (base lutBase : BitVec 64) (s : State) (P : SepProp)
    (bytes : Fin 64 → UInt8)
    (hpc : s.pc = base + Stage1Labels.bs_after_nibbles) (hrun : s.status = .Running)
    (hnib : NibbleVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5) (s.readVReg128 2#5)
      (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5) (s.readVReg128 6#5)
      (s.readVReg128 7#5))
    (hc : CommonConsts lutBase s) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_3mask) s P
      (sepPost (fun sf =>
          ClsVecsNobs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5)
            (sf.readVReg128 2#5) (sf.readVReg128 3#5) ∧
          CommonConsts lutBase sf ∧
          sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq upperVregs s sf) P) := by
  refine SepWP.mono (bs_cls_exec base s P hpc hrun) ?_
  intro sf Pf _ _ ⟨⟨e0, e1, e2, e3, esp, eg, ev⟩, hent⟩
  have hcls := ClsVecsNobs.of_nibbles hnib
  rw [hc.v26, hc.v27] at e0 e1 e2 e3
  refine ⟨⟨?_, hc.of_frame (eg.mono commonConstGprs_sub_all) (ev.mono (by decide)), esp, eg, ev⟩,
    hent⟩
  rw [e0, e1, e2, e3]
  exact hcls

theorem keptGprs_sub_all : ∀ r ∈ keptGprs, r ∈ allGprs := by
  intro r hr
  simp only [keptGprs, allGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

/-- `prog.fetch (base + a + 4#64)` from the decode lemma of `a + 4`. -/
local macro "fetchA " d:ident : term =>
  `((by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using stage1_fetch _ $d))

/-! ## Mode 0: 2-mask Stage 1A (`.Lnobs_2mask`) -/

private theorem nobs_2mask_bmap_exec (base : BitVec 64) (s : State) (F : SepProp)
    (bmapAddr bmOld : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.nobs_2mask) (hrun : s.status = .Running)
    (hx26 : s.readReg64 .x26 = bmapAddr) :
    SepWP (stage1WordsProgram base) (base + 0x220#64) s ((bmapAddr ↦₆₄ bmOld) ∗ F)
      (sepPost (fun sf =>
          sf.readReg64 .x26 = bmapAddr + 8#64 ∧
          sf.sp = s.sp ∧ GprsEq keptGprsNo26 s sf ∧
          sf.readReg64 .x16 = s.readReg64 .x16 ∧
          sf.readReg64 .x21 = s.readReg64 .x21 ∧
          sf.readReg64 .x22 = s.readReg64 .x22 ∧
          sf.readReg64 .x23 = s.readReg64 .x23 ∧
          (∀ i, sf.readVReg128 i = s.readVReg128 i))
        ((bmapAddr ↦₆₄ 0#64) ∗ F)) := by
  change s.pc = base + 0x21c#64 at hpc
  have := stage1_fetch base stage1_decode_0x21c
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, keptGprsNo26,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

private theorem nobs_2mask_neon_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x220#64) (hrun : s.status = .Running)
    (hv24 : s.readVReg128 24#5 = bitMaskVec) (hv28 : s.readVReg128 28#5 = splat8 0x1f#8)
    (hv29 : s.readVReg128 29#5 = splat8 0x3c#8) :
    SepWP (stage1WordsProgram base) (base + 0x27c#64) s P
      (sepPost (fun sf =>
          sf.readVReg128 4#5 = mask2Vec (s.readVReg128 16#5) (s.readVReg128 17#5)
            (s.readVReg128 18#5) (s.readVReg128 19#5) ∧
          sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq keptVregs s sf) P) := by
  have := stage1_fetch base stage1_decode_0x220
  have := stage1_fetch base stage1_decode_0x224
  have := stage1_fetch base stage1_decode_0x228
  have := stage1_fetch base stage1_decode_0x22c
  have := stage1_fetch base stage1_decode_0x230
  have := stage1_fetch base stage1_decode_0x234
  have := stage1_fetch base stage1_decode_0x238
  have := stage1_fetch base stage1_decode_0x23c
  have := stage1_fetch base stage1_decode_0x240
  have := stage1_fetch base stage1_decode_0x244
  have := stage1_fetch base stage1_decode_0x248
  have := stage1_fetch base stage1_decode_0x24c
  have := stage1_fetch base stage1_decode_0x250
  have := stage1_fetch base stage1_decode_0x254
  have := stage1_fetch base stage1_decode_0x258
  have := stage1_fetch base stage1_decode_0x25c
  have := stage1_fetch base stage1_decode_0x260
  have := stage1_fetch base stage1_decode_0x264
  have := stage1_fetch base stage1_decode_0x268
  have := stage1_fetch base stage1_decode_0x26c
  have := stage1_fetch base stage1_decode_0x270
  have := stage1_fetch base stage1_decode_0x274
  have := stage1_fetch base stage1_decode_0x278
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allGprs, keptVregs, mask2Vec, mmVec, ← hv24, ← hv28, ← hv29,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_cmtst16 (base + 0x220#64) (base + 0x224#64)
  nstep2 n_cmtst16 (base + 0x224#64) (base + 0x228#64)
  nstep2 n_cmtst16 (base + 0x228#64) (base + 0x22c#64)
  nstep2 n_cmtst16 (base + 0x22c#64) (base + 0x230#64)
  nstep2 n_cmtst16 (base + 0x230#64) (base + 0x234#64)
  nstep2 n_cmtst16 (base + 0x234#64) (base + 0x238#64)
  nstep2 n_cmtst16 (base + 0x238#64) (base + 0x23c#64)
  nstep2 n_cmtst16 (base + 0x23c#64) (base + 0x240#64)
  nstep2 n_and16 (base + 0x240#64) (base + 0x244#64)
  nstep2 n_and16 (base + 0x244#64) (base + 0x248#64)
  nstep2 n_and16 (base + 0x248#64) (base + 0x24c#64)
  nstep2 n_and16 (base + 0x24c#64) (base + 0x250#64)
  nstep2 n_and16 (base + 0x250#64) (base + 0x254#64)
  nstep2 n_and16 (base + 0x254#64) (base + 0x258#64)
  nstep2 n_and16 (base + 0x258#64) (base + 0x25c#64)
  nstep2 n_and16 (base + 0x25c#64) (base + 0x260#64)
  nstep2 n_addp16 (base + 0x260#64) (base + 0x264#64)
  nstep2 n_addp16 (base + 0x264#64) (base + 0x268#64)
  nstep2 n_addp16 (base + 0x268#64) (base + 0x26c#64)
  nstep2 n_addp16 (base + 0x26c#64) (base + 0x270#64)
  nstep2 n_addp16 (base + 0x270#64) (base + 0x274#64)
  nstep2 n_addp16 (base + 0x274#64) (base + 0x278#64)
  nstep2 n_addp16 (base + 0x278#64) (base + 0x27c#64)
  wp_done

/-- **Mode 0 2-mask Stage 1A + ring swap** (`.Lnobs_2mask` `0x21c` → `0x2d8`).

    Stores `0#64` to the backslash bitmap cell at `bmapAddr` (`x26 += 8`), then computes
    `stage1BlockStep bytes st0`, pushing the structural mask into ring slot `n % 4`
    (popping the previous content into `x10`), advancing `x16` to `(n + 1) % 4`, and
    updating `x21` / `x22` / `x23`. -/
theorem nobs_2mask_ring_spec (base lutBase : BitVec 64) (s : State) (F : SepProp)
    (bytes : Fin 64 → UInt8) (st0 : Stage1State) (spv bmapAddr bmOld : BitVec 64)
    (r : Fin 4 → BitVec 64) (n : Nat)
    (hpc : s.pc = base + Stage1Labels.nobs_2mask) (hrun : s.status = .Running)
    (hcls : ClsVecsNobs bytes (s.readVReg128 16#5) (s.readVReg128 17#5)
      (s.readVReg128 18#5) (s.readVReg128 19#5))
    (hc : CommonConsts lutBase s)
    (hv29 : s.readVReg128 29#5 = splat8 0x3c#8)
    (hesc : st0.escaped = false) (hbs : hasBackslash bytes = false)
    (hx21 : s.readReg64 .x21 = 0#64)
    (hx22 : s.readReg64 .x22 = encInStr st0.inString)
    (hx23 : s.readReg64 .x23 = encScalar st0.prevWasScalar)
    (hx26 : s.readReg64 .x26 = bmapAddr)
    (hx16 : s.readReg64 .x16 = BitVec.ofNat 64 (8 * (n % 4)))
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + 0x2d8#64) s (ringMem spv r ∗ (bmapAddr ↦₆₄ bmOld) ∗ F)
      (sepPost (fun sf =>
        sf.readReg64 .x10 = r ⟨n % 4, by omega⟩ ∧
        sf.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + 1) % 4)) ∧
        sf.readReg64 .x21 = encEsc (stage1BlockStep bytes st0).2.escaped ∧
        sf.readReg64 .x22 = encInStr (stage1BlockStep bytes st0).2.inString ∧
        sf.readReg64 .x23 = encScalar (stage1BlockStep bytes st0).2.prevWasScalar ∧
        sf.readReg64 .x26 = bmapAddr + 8#64 ∧
        CommonConsts lutBase sf ∧ sf.sp = s.sp ∧
        GprsEq keptGprsNo26 s sf ∧ VregsEq keptVregs s sf)
        (ringMem spv (ringSet r ⟨n % 4, by omega⟩ (stage1BlockStep bytes st0).1) ∗
          (bmapAddr ↦₆₄ 0#64) ∗ F)) := by
  rw [← stage1BlockMath2Mask_eq_stage1BlockStep bytes st0 hesc
    ((hasBackslash_eq_false_iff bytes).mp hbs), stage1BlockMath2Mask_eq_blockCore2]
  refine SepWP.seq (SepWP.weaken_pre (Entails.of_eq (by ac_rfl))
    (nobs_2mask_bmap_exec base s (ringMem spv r ∗ F) bmapAddr bmOld hpc hrun hx26)) ?_
  intro sb Pb hpcb hrunb ⟨⟨b26, bsp, bg, b16, b21, b22, b23, bv⟩, hentb⟩
  refine SepWP.weaken_pre hentb ?_
  refine SepWP.seq (nobs_2mask_neon_exec base sb _ hpcb hrunb
    ((bv 24#5).trans hc.v24) ((bv 28#5).trans hc.v28) ((bv 29#5).trans hv29)) ?_
  intro sm Pm hpcm hrunm ⟨⟨m4, msp, mg, mv⟩, hentm⟩
  have hclsb : ClsVecsNobs bytes (sb.readVReg128 16#5) (sb.readVReg128 17#5)
      (sb.readVReg128 18#5) (sb.readVReg128 19#5) := by
    rw [bv 16#5, bv 17#5, bv 18#5, bv 19#5]; exact hcls
  obtain ⟨hl0, hl1⟩ := mask2Vec_lanes bytes _ _ _ _ hclsb
  have h := tail2_ring_gen (stage1WordsProgram base) (base + 0x27c#64) sm
    ((bmapAddr ↦₆₄ 0#64) ∗ F) spv r n
    (packBits64 (fun i => clsM0 (bytes i).toBitVec))
    (packBits64 (fun i => clsM1Nobs (bytes i).toBitVec)) st0
    (stage1_fetch base stage1_decode_0x27c) (fetchA stage1_decode_0x280)
    (fetchA stage1_decode_0x284) (fetchA stage1_decode_0x288) (fetchA stage1_decode_0x28c)
    (fetchA stage1_decode_0x290) (fetchA stage1_decode_0x294) (fetchA stage1_decode_0x298)
    (fetchA stage1_decode_0x29c) (fetchA stage1_decode_0x2a0) (fetchA stage1_decode_0x2a4)
    (fetchA stage1_decode_0x2a8) (fetchA stage1_decode_0x2ac) (fetchA stage1_decode_0x2b0)
    (fetchA stage1_decode_0x2b4) (fetchA stage1_decode_0x2b8) (fetchA stage1_decode_0x2bc)
    (fetchA stage1_decode_0x2c0) (fetchA stage1_decode_0x2c4) (fetchA stage1_decode_0x2c8)
    (fetchA stage1_decode_0x2cc) (fetchA stage1_decode_0x2d0) (fetchA stage1_decode_0x2d4)
    hpcm hrunm (by rw [m4]; exact hl0) (by rw [m4]; exact hl1)
    ((mg .x22 (by simp [allGprs])).trans (b22.trans hx22))
    ((mg .x23 (by simp [allGprs])).trans (b23.trans hx23))
    ((mv 31#5 (by decide)).trans ((bv 31#5).trans hc.v31)) (msp.trans (bsp.trans hsp)) halign
    ((mg .x16 (by simp [allGprs])).trans (b16.trans hx16))
  rw [show base + 0x27c#64 + 92#64 = base + 0x2d8#64 by pc4] at h
  refine SepWP.weaken_pre (Entails.trans hentm (Entails.of_eq (by ac_rfl))) (SepWP.mono h ?_)
  intro sf Pf _ _ ⟨⟨f10, f16, f21, f22, f23, fsp, fg, fv⟩, hentf⟩
  have hg : GprsEq keptGprsNo26 s sf :=
    bg.trans (((mg.mono keptGprs_sub_all).trans fg).mono keptGprsNo26_sub)
  have hv : VregsEq keptVregs s sf :=
    (show VregsEq keptVregs s sb from fun i _ => bv i).trans (mv.trans fv)
  refine ⟨⟨f10, f16, ?_, f22, f23,
    (fg .x26 (by simp [keptGprs])).trans ((mg .x26 (by simp [allGprs])).trans b26),
    hc.of_frame (hg.mono commonConstGprs_sub_no26) (hv.mono commonConstVregs_sub),
    fsp.trans (msp.trans bsp), hg, hv⟩, hentf⟩
  rw [f21, mg .x21 (by simp [allGprs]), b21, hx21]
  rfl

/-! ## Mode 2: 2-mask Stage 1A (`0x744`) -/

private theorem utf8_2mask_neon_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x744#64) (hrun : s.status = .Running)
    (hv24 : s.readVReg128 24#5 = bitMaskVec) (hv28 : s.readVReg128 28#5 = splat8 0x1f#8)
    (hv29 : s.readVReg128 29#5 = splat8 0x3c#8) :
    SepWP (stage1WordsProgram base) (base + 0x7a0#64) s P
      (sepPost (fun sf =>
          sf.readVReg128 4#5 = mask2Vec (s.readVReg128 0#5) (s.readVReg128 1#5)
            (s.readVReg128 2#5) (s.readVReg128 3#5) ∧
          sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq keptVregs s sf) P) := by
  have := stage1_fetch base stage1_decode_0x744
  have := stage1_fetch base stage1_decode_0x748
  have := stage1_fetch base stage1_decode_0x74c
  have := stage1_fetch base stage1_decode_0x750
  have := stage1_fetch base stage1_decode_0x754
  have := stage1_fetch base stage1_decode_0x758
  have := stage1_fetch base stage1_decode_0x75c
  have := stage1_fetch base stage1_decode_0x760
  have := stage1_fetch base stage1_decode_0x764
  have := stage1_fetch base stage1_decode_0x768
  have := stage1_fetch base stage1_decode_0x76c
  have := stage1_fetch base stage1_decode_0x770
  have := stage1_fetch base stage1_decode_0x774
  have := stage1_fetch base stage1_decode_0x778
  have := stage1_fetch base stage1_decode_0x77c
  have := stage1_fetch base stage1_decode_0x780
  have := stage1_fetch base stage1_decode_0x784
  have := stage1_fetch base stage1_decode_0x788
  have := stage1_fetch base stage1_decode_0x78c
  have := stage1_fetch base stage1_decode_0x790
  have := stage1_fetch base stage1_decode_0x794
  have := stage1_fetch base stage1_decode_0x798
  have := stage1_fetch base stage1_decode_0x79c
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allGprs, keptVregs, mask2Vec, mmVec, ← hv24, ← hv28, ← hv29,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_cmtst16 (base + 0x744#64) (base + 0x748#64)
  nstep2 n_cmtst16 (base + 0x748#64) (base + 0x74c#64)
  nstep2 n_cmtst16 (base + 0x74c#64) (base + 0x750#64)
  nstep2 n_cmtst16 (base + 0x750#64) (base + 0x754#64)
  nstep2 n_cmtst16 (base + 0x754#64) (base + 0x758#64)
  nstep2 n_cmtst16 (base + 0x758#64) (base + 0x75c#64)
  nstep2 n_cmtst16 (base + 0x75c#64) (base + 0x760#64)
  nstep2 n_cmtst16 (base + 0x760#64) (base + 0x764#64)
  nstep2 n_and16 (base + 0x764#64) (base + 0x768#64)
  nstep2 n_and16 (base + 0x768#64) (base + 0x76c#64)
  nstep2 n_and16 (base + 0x76c#64) (base + 0x770#64)
  nstep2 n_and16 (base + 0x770#64) (base + 0x774#64)
  nstep2 n_and16 (base + 0x774#64) (base + 0x778#64)
  nstep2 n_and16 (base + 0x778#64) (base + 0x77c#64)
  nstep2 n_and16 (base + 0x77c#64) (base + 0x780#64)
  nstep2 n_and16 (base + 0x780#64) (base + 0x784#64)
  nstep2 n_addp16 (base + 0x784#64) (base + 0x788#64)
  nstep2 n_addp16 (base + 0x788#64) (base + 0x78c#64)
  nstep2 n_addp16 (base + 0x78c#64) (base + 0x790#64)
  nstep2 n_addp16 (base + 0x790#64) (base + 0x794#64)
  nstep2 n_addp16 (base + 0x794#64) (base + 0x798#64)
  nstep2 n_addp16 (base + 0x798#64) (base + 0x79c#64)
  nstep2 n_addp16 (base + 0x79c#64) (base + 0x7a0#64)
  wp_done

/-- **Mode 2 2-mask Stage 1A + ring swap** (`0x744` → `0x7fc`, the no-backslash exit of
    `Utf8Asm.utf8_nobs_utf8_cls_spec`).

    With the class vectors `ClsVecsNobs bytes` in `v0..v3`, `v29 = splat8 0x3c`, a block
    without backslash and a carried state `st0` that is not `escaped` (`x21 = 0`), computes
    `stage1BlockStep bytes st0`: the structural mask is pushed into ring slot `n % 4` (whose
    previous content is popped into `x10`), `x16` advances to slot `(n + 1) % 4`, and
    `x21` / `x22` / `x23` carry the next scanner state. Preserves `CommonConsts`, `sp`,
    `x0, x1, x2, x18..x20, x24..x30` (`keptGprs`), `v8..v15, v24..v31` (`keptVregs`) and the
    rest of memory `F`. -/
theorem utf8_2mask_ring_spec (base lutBase : BitVec 64) (s : State) (F : SepProp)
    (bytes : Fin 64 → UInt8) (st0 : Stage1State) (spv : BitVec 64) (r : Fin 4 → BitVec 64)
    (n : Nat)
    (hpc : s.pc = base + 0x744#64) (hrun : s.status = .Running)
    (hcls : ClsVecsNobs bytes (s.readVReg128 0#5) (s.readVReg128 1#5)
      (s.readVReg128 2#5) (s.readVReg128 3#5))
    (hc : CommonConsts lutBase s)
    (hv29 : s.readVReg128 29#5 = splat8 0x3c#8)
    (hesc : st0.escaped = false) (hbs : hasBackslash bytes = false)
    (hx21 : s.readReg64 .x21 = 0#64)
    (hx22 : s.readReg64 .x22 = encInStr st0.inString)
    (hx23 : s.readReg64 .x23 = encScalar st0.prevWasScalar)
    (hx16 : s.readReg64 .x16 = BitVec.ofNat 64 (8 * (n % 4)))
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + 0x7fc#64) s (ringMem spv r ∗ F)
      (sepPost (fun sf =>
        sf.readReg64 .x10 = r ⟨n % 4, by omega⟩ ∧
        sf.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + 1) % 4)) ∧
        sf.readReg64 .x21 = encEsc (stage1BlockStep bytes st0).2.escaped ∧
        sf.readReg64 .x22 = encInStr (stage1BlockStep bytes st0).2.inString ∧
        sf.readReg64 .x23 = encScalar (stage1BlockStep bytes st0).2.prevWasScalar ∧
        CommonConsts lutBase sf ∧ sf.sp = s.sp ∧
        GprsEq keptGprs s sf ∧ VregsEq keptVregs s sf)
        (ringMem spv (ringSet r ⟨n % 4, by omega⟩ (stage1BlockStep bytes st0).1) ∗ F)) := by
  rw [← stage1BlockMath2Mask_eq_stage1BlockStep bytes st0 hesc
    ((hasBackslash_eq_false_iff bytes).mp hbs), stage1BlockMath2Mask_eq_blockCore2]
  refine SepWP.seq (utf8_2mask_neon_exec base s _ hpc hrun hc.v24 hc.v28 hv29) ?_
  intro sm Pm hpcm hrunm ⟨⟨m4, msp, mg, mv⟩, hentm⟩
  refine SepWP.weaken_pre hentm ?_
  obtain ⟨hl0, hl1⟩ := mask2Vec_lanes bytes _ _ _ _ hcls
  have h := tail2_ring_gen (stage1WordsProgram base) (base + 0x7a0#64) sm F spv r n
    (packBits64 (fun i => clsM0 (bytes i).toBitVec))
    (packBits64 (fun i => clsM1Nobs (bytes i).toBitVec)) st0
    (stage1_fetch base stage1_decode_0x7a0) (fetchA stage1_decode_0x7a4)
    (fetchA stage1_decode_0x7a8) (fetchA stage1_decode_0x7ac) (fetchA stage1_decode_0x7b0)
    (fetchA stage1_decode_0x7b4) (fetchA stage1_decode_0x7b8) (fetchA stage1_decode_0x7bc)
    (fetchA stage1_decode_0x7c0) (fetchA stage1_decode_0x7c4) (fetchA stage1_decode_0x7c8)
    (fetchA stage1_decode_0x7cc) (fetchA stage1_decode_0x7d0) (fetchA stage1_decode_0x7d4)
    (fetchA stage1_decode_0x7d8) (fetchA stage1_decode_0x7dc) (fetchA stage1_decode_0x7e0)
    (fetchA stage1_decode_0x7e4) (fetchA stage1_decode_0x7e8) (fetchA stage1_decode_0x7ec)
    (fetchA stage1_decode_0x7f0) (fetchA stage1_decode_0x7f4) (fetchA stage1_decode_0x7f8)
    hpcm hrunm (by rw [m4]; exact hl0) (by rw [m4]; exact hl1)
    ((mg .x22 (by simp [allGprs])).trans hx22) ((mg .x23 (by simp [allGprs])).trans hx23)
    ((mv 31#5 (by decide)).trans hc.v31) (msp.trans hsp) halign
    ((mg .x16 (by simp [allGprs])).trans hx16)
  rw [show base + 0x7a0#64 + 92#64 = base + 0x7fc#64 by pc4] at h
  refine SepWP.mono h ?_
  intro sf Pf _ _ ⟨⟨f10, f16, f21, f22, f23, fsp, fg, fv⟩, hentf⟩
  have hg : GprsEq keptGprs s sf := (mg.mono keptGprs_sub_all).trans fg
  have hv : VregsEq keptVregs s sf := mv.trans fv
  refine ⟨⟨f10, f16, ?_, f22, f23,
    hc.of_frame (hg.mono commonConstGprs_sub) (hv.mono commonConstVregs_sub),
    fsp.trans msp, hg, hv⟩, hentf⟩
  rw [f21, mg .x21 (by simp [allGprs]), hx21]
  rfl

/-! ## Mode 1: 3-mask Stage 1A (`.Lbs_3mask`) -/

private theorem bs_3mask_neon_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.bs_3mask) (hrun : s.status = .Running)
    (hv24 : s.readVReg128 24#5 = bitMaskVec) (hv28 : s.readVReg128 28#5 = splat8 0x1f#8)
    (hv29 : s.readVReg128 29#5 = splat8 0x5c#8) (hv30 : s.readVReg128 30#5 = splat8 0x60#8) :
    SepWP (stage1WordsProgram base) (base + 0xce8#64) s P
      (sepPost (fun sf =>
          sf.readVReg128 4#5 = mask01Vec (s.readVReg128 0#5) (s.readVReg128 1#5)
            (s.readVReg128 2#5) (s.readVReg128 3#5) ∧
          sf.readVReg128 20#5 = mask2VecM2 (s.readVReg128 0#5) (s.readVReg128 1#5)
            (s.readVReg128 2#5) (s.readVReg128 3#5) ∧
          sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq keptVregs s sf) P) := by
  change s.pc = base + 0xc5c#64 at hpc
  have := stage1_fetch base stage1_decode_0xc5c
  have := stage1_fetch base stage1_decode_0xc60
  have := stage1_fetch base stage1_decode_0xc64
  have := stage1_fetch base stage1_decode_0xc68
  have := stage1_fetch base stage1_decode_0xc6c
  have := stage1_fetch base stage1_decode_0xc70
  have := stage1_fetch base stage1_decode_0xc74
  have := stage1_fetch base stage1_decode_0xc78
  have := stage1_fetch base stage1_decode_0xc7c
  have := stage1_fetch base stage1_decode_0xc80
  have := stage1_fetch base stage1_decode_0xc84
  have := stage1_fetch base stage1_decode_0xc88
  have := stage1_fetch base stage1_decode_0xc8c
  have := stage1_fetch base stage1_decode_0xc90
  have := stage1_fetch base stage1_decode_0xc94
  have := stage1_fetch base stage1_decode_0xc98
  have := stage1_fetch base stage1_decode_0xc9c
  have := stage1_fetch base stage1_decode_0xca0
  have := stage1_fetch base stage1_decode_0xca4
  have := stage1_fetch base stage1_decode_0xca8
  have := stage1_fetch base stage1_decode_0xcac
  have := stage1_fetch base stage1_decode_0xcb0
  have := stage1_fetch base stage1_decode_0xcb4
  have := stage1_fetch base stage1_decode_0xcb8
  have := stage1_fetch base stage1_decode_0xcbc
  have := stage1_fetch base stage1_decode_0xcc0
  have := stage1_fetch base stage1_decode_0xcc4
  have := stage1_fetch base stage1_decode_0xcc8
  have := stage1_fetch base stage1_decode_0xccc
  have := stage1_fetch base stage1_decode_0xcd0
  have := stage1_fetch base stage1_decode_0xcd4
  have := stage1_fetch base stage1_decode_0xcd8
  have := stage1_fetch base stage1_decode_0xcdc
  have := stage1_fetch base stage1_decode_0xce0
  have := stage1_fetch base stage1_decode_0xce4
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allGprs, keptVregs, mask01Vec, mask2VecM2, mmVec,
    ← hv24, ← hv28, ← hv29, ← hv30,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_cmtst16 (base + 0xc5c#64) (base + 0xc60#64)
  nstep2 n_cmtst16 (base + 0xc60#64) (base + 0xc64#64)
  nstep2 n_cmtst16 (base + 0xc64#64) (base + 0xc68#64)
  nstep2 n_cmtst16 (base + 0xc68#64) (base + 0xc6c#64)
  nstep2 n_cmtst16 (base + 0xc6c#64) (base + 0xc70#64)
  nstep2 n_cmtst16 (base + 0xc70#64) (base + 0xc74#64)
  nstep2 n_cmtst16 (base + 0xc74#64) (base + 0xc78#64)
  nstep2 n_cmtst16 (base + 0xc78#64) (base + 0xc7c#64)
  nstep2 n_cmtst16 (base + 0xc7c#64) (base + 0xc80#64)
  nstep2 n_cmtst16 (base + 0xc80#64) (base + 0xc84#64)
  nstep2 n_cmtst16 (base + 0xc84#64) (base + 0xc88#64)
  nstep2 n_cmtst16 (base + 0xc88#64) (base + 0xc8c#64)
  nstep2 n_and16 (base + 0xc8c#64) (base + 0xc90#64)
  nstep2 n_and16 (base + 0xc90#64) (base + 0xc94#64)
  nstep2 n_and16 (base + 0xc94#64) (base + 0xc98#64)
  nstep2 n_and16 (base + 0xc98#64) (base + 0xc9c#64)
  nstep2 n_and16 (base + 0xc9c#64) (base + 0xca0#64)
  nstep2 n_and16 (base + 0xca0#64) (base + 0xca4#64)
  nstep2 n_and16 (base + 0xca4#64) (base + 0xca8#64)
  nstep2 n_and16 (base + 0xca8#64) (base + 0xcac#64)
  nstep2 n_and16 (base + 0xcac#64) (base + 0xcb0#64)
  nstep2 n_and16 (base + 0xcb0#64) (base + 0xcb4#64)
  nstep2 n_and16 (base + 0xcb4#64) (base + 0xcb8#64)
  nstep2 n_and16 (base + 0xcb8#64) (base + 0xcbc#64)
  nstep2 n_addp16 (base + 0xcbc#64) (base + 0xcc0#64)
  nstep2 n_addp16 (base + 0xcc0#64) (base + 0xcc4#64)
  nstep2 n_addp16 (base + 0xcc4#64) (base + 0xcc8#64)
  nstep2 n_addp16 (base + 0xcc8#64) (base + 0xccc#64)
  nstep2 n_addp16 (base + 0xccc#64) (base + 0xcd0#64)
  nstep2 n_addp16 (base + 0xcd0#64) (base + 0xcd4#64)
  nstep2 n_addp16 (base + 0xcd4#64) (base + 0xcd8#64)
  nstep2 n_addp16 (base + 0xcd8#64) (base + 0xcdc#64)
  nstep2 n_addp16 (base + 0xcdc#64) (base + 0xce0#64)
  nstep2 n_addp16 (base + 0xce0#64) (base + 0xce4#64)
  nstep2 n_addp16 (base + 0xce4#64) (base + 0xce8#64)
  wp_done

/-- `stage1BlockMath` with the three class bitmasks abstracted. -/
def blockCore (m0 m1 m2 : BitVec 64) (st0 : Stage1State) : BitVec 64 × Stage1State :=
  let sep  := m0
  let op   := m0 &&& m1
  let bs   := m2 &&& m1
  let rawQ := m2 &&& ~~~m1
  let (escaped, nextEsc) := findEscaped bs st0.escaped
  let realQ := rawQ &&& ~~~escaped
  let (inStr, nextInStr) := computeInString realQ st0.inString
  let scalars := ~~~(inStr ||| realQ ||| sep)
  let ps : BitVec 64 := if st0.prevWasScalar then 1#64 else 0#64
  let scalarStarts := scalars &&& ~~~((scalars <<< 1) ||| ps)
  let nextPrevScalar := scalars.getLsbD 63
  let structurals := (op &&& ~~~inStr) ||| realQ ||| scalarStarts
  (structurals, { inString := nextInStr, escaped := nextEsc, prevWasScalar := nextPrevScalar })

theorem stage1BlockMath_eq_blockCore (bytes : Fin 64 → UInt8) (st0 : Stage1State) :
    stage1BlockMath bytes st0 =
      blockCore (packBits64 (fun i => clsM0 (bytes i).toBitVec))
        (packBits64 (fun i => clsM1 (bytes i).toBitVec))
        (packBits64 (fun i => clsM2 (bytes i).toBitVec)) st0 := rfl

theorem packBits64_bs_eq_blockBsMask (bytes : Fin 64 → UInt8) :
    packBits64 (fun i => clsM2 (bytes i).toBitVec) &&&
      packBits64 (fun i => clsM1 (bytes i).toBitVec) = blockBsMask bytes := by
  have hcls : ∀ b : UInt8, (clsM2 b.toBitVec && clsM1 b.toBitVec) = (b == 0x5c) := by
    intro b
    have h : ∀ x : BitVec 8, (clsM2 x && clsM1 x) = ((⟨x⟩ : UInt8) == 0x5c) := by decide
    exact h b.toBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (packBits64 (fun i => clsM2 (bytes i).toBitVec) &&&
      packBits64 (fun i => clsM1 (bytes i).toBitVec)).getLsbD k =
    (packBits64 (fun i => bytes i == 0x5c)).getLsbD k
  simp only [BitVec.getLsbD_and, getLsbD_packBits64 _ _ hk, hcls]

theorem blockBsMask_eq_zero_iff (bytes : Fin 64 → UInt8) :
    blockBsMask bytes = 0#64 ↔ hasBackslash bytes = false := by
  rw [hasBackslash_eq_false_iff]
  change packBits64 (fun i => bytes i == 0x5c) = 0#64 ↔ ∀ i : Fin 64, bytes i ≠ 0x5c
  constructor
  · intro h i
    have hb := congrArg (fun v => v.getLsbD i.val) h
    simp only [getLsbD_packBits64, i.isLt, BitVec.getLsbD_zero, beq_eq_false_iff_ne] at hb
    exact hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [getLsbD_packBits64 _ _ hk, BitVec.getLsbD_zero, beq_eq_false_iff_ne]
    exact h ⟨k, hk⟩

theorem bs_or_esc_zero_iff (bytes : Fin 64 → UInt8) (esc : Bool) :
    ((blockBsMask bytes ||| encEsc esc) = 0#64) ↔
      (hasBackslash bytes = false ∧ esc = false) := by
  rw [← blockBsMask_eq_zero_iff]
  cases esc
  · simp [encEsc]
  simp only [Bool.true_eq_false, and_false, iff_false]
  intro h
  have hb := congrArg (fun v => v.getLsbD 0) h
  simp [encEsc] at hb

/-- The 3-mask scalar tail (`fmov x6, d4` at `0xce8` … `orr x10, x10, x9` at `0xd74`):
    stores `m2 &&& m1` to `[x26], #8`, runs the escape carry chain, updates streak `x19`,
    computes the `pmull` prefix-XOR and structural mask. -/
private theorem bs_3mask_scalar_exec (base : BitVec 64) (s : State) (F : SepProp)
    (m0 m1 m2 : BitVec 64) (st : Stage1State) (bmapAddr bmOld : BitVec 64)
    (hpc : s.pc = base + 0xce8#64) (hrun : s.status = .Running)
    (hv4lo : lane64 (s.readVReg128 4#5) 0 = m0) (hv4hi : lane64 (s.readVReg128 4#5) 1 = m1)
    (hv20 : lane64 (s.readVReg128 20#5) 0 = m2)
    (hx21 : s.readReg64 .x21 = encEsc st.escaped)
    (hx22 : s.readReg64 .x22 = encInStr st.inString)
    (hx23 : s.readReg64 .x23 = encScalar st.prevWasScalar)
    (hx26 : s.readReg64 .x26 = bmapAddr)
    (hv31 : s.readVReg128 31#5 = (0xffffffffffffffff#64).zeroExtend 128) :
    SepWP (stage1WordsProgram base) (base + 0xd78#64) s ((bmapAddr ↦₆₄ bmOld) ∗ F)
      (sepPost (fun sf =>
        sf.readReg64 .x10 = (blockCore m0 m1 m2 st).1 ∧
        sf.readReg64 .x21 = encEsc (blockCore m0 m1 m2 st).2.escaped ∧
        sf.readReg64 .x22 = encInStr (blockCore m0 m1 m2 st).2.inString ∧
        sf.readReg64 .x23 = encScalar (blockCore m0 m1 m2 st).2.prevWasScalar ∧
        sf.readReg64 .x26 = bmapAddr + 8#64 ∧
        sf.readReg64 .x19 =
          (if ((m2 &&& m1) ||| encEsc (blockCore m0 m1 m2 st).2.escaped) = 0#64
           then s.readReg64 .x19 + 1#64 else 0#64) ∧
        sf.readReg64 .x16 = s.readReg64 .x16 ∧
        sf.sp = s.sp ∧ GprsEq keptGprsBs s sf ∧ VregsEq keptVregs s sf)
        ((bmapAddr ↦₆₄ (m2 &&& m1)) ∗ F)) := by
  have hf0 := stage1_fetch base stage1_decode_0xce8
  have hf1 := stage1_fetch base stage1_decode_0xcec
  have hf2 := stage1_fetch base stage1_decode_0xcf0
  have hf3 := stage1_fetch base stage1_decode_0xcf4
  have hf4 := stage1_fetch base stage1_decode_0xcf8
  have hf5 := stage1_fetch base stage1_decode_0xcfc
  have hf6 := stage1_fetch base stage1_decode_0xd00
  have hf7 := stage1_fetch base stage1_decode_0xd04
  have hf8 := stage1_fetch base stage1_decode_0xd08
  have hf9 := stage1_fetch base stage1_decode_0xd0c
  have hf10 := stage1_fetch base stage1_decode_0xd10
  have hf11 := stage1_fetch base stage1_decode_0xd14
  have hf12 := stage1_fetch base stage1_decode_0xd18
  have hf13 := stage1_fetch base stage1_decode_0xd1c
  have hf14 := stage1_fetch base stage1_decode_0xd20
  have hf15 := stage1_fetch base stage1_decode_0xd24
  have hf16 := stage1_fetch base stage1_decode_0xd28
  have hf17 := stage1_fetch base stage1_decode_0xd2c
  have hf18 := stage1_fetch base stage1_decode_0xd30
  have hf19 := stage1_fetch base stage1_decode_0xd34
  have hf20 := stage1_fetch base stage1_decode_0xd38
  have hf21 := stage1_fetch base stage1_decode_0xd3c
  have hf22 := stage1_fetch base stage1_decode_0xd40
  have hf23 := stage1_fetch base stage1_decode_0xd44
  have hf24 := stage1_fetch base stage1_decode_0xd48
  have hf25 := stage1_fetch base stage1_decode_0xd4c
  have hf26 := stage1_fetch base stage1_decode_0xd50
  have hf27 := stage1_fetch base stage1_decode_0xd54
  have hf28 := stage1_fetch base stage1_decode_0xd58
  have hf29 := stage1_fetch base stage1_decode_0xd5c
  have hf30 := stage1_fetch base stage1_decode_0xd60
  have hf31 := stage1_fetch base stage1_decode_0xd64
  have hf32 := stage1_fetch base stage1_decode_0xd68
  have hf33 := stage1_fetch base stage1_decode_0xd6c
  have hf34 := stage1_fetch base stage1_decode_0xd70
  have hf35 := stage1_fetch base stage1_decode_0xd74
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, keptGprsBs, keptVregs, List.forall_mem_cons,
    List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine h_fmovXD (.gpr 6#5) (pc' := base + 0xcec#64) hpc hrun hf0 rfl rfl (by pc4) ?_
  refine h_umovD1 (.gpr 14#5) (pc' := base + 0xcf0#64) (by wp_norm_lhs) (by wp_norm_lhs) hf1 rfl
    (by wp_norm_lhs) (by pc4) ?_
  refine h_fmovXD (.gpr 15#5) (pc' := base + 0xcf4#64) (by wp_norm_lhs) (by wp_norm_lhs) hf2 rfl
    (by wp_norm_lhs) (by pc4) ?_
  simp only [hv4lo, hv4hi, hv20]
  sym_block
  refine h_fmovDX (.gpr 3#5) (pc' := base + 0xd44#64) (by wp_norm_lhs) (by wp_norm_lhs) hf22 rfl
    (by wp_norm_lhs) (by pc4) ?_
  refine h_pmull1q (pc' := base + 0xd48#64) (by wp_norm_lhs) (by wp_norm_lhs) hf23
    (by wp_norm_lhs) (by wp_norm_lhs) (by pc4) ?_
  refine h_fmovXD (.gpr 7#5) (pc' := base + 0xd4c#64) (by wp_norm_lhs) (by wp_norm_lhs) hf24 rfl
    (by wp_norm_lhs) (by pc4) ?_
  rw [pmull_prefixXor]
  sym_block
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Entails.refl _⟩
  all_goals try refine Eq.trans (b := ?_) (by wp_norm_lhs) ?_
  · simp only [blockCore, findEscaped, computeInString, prefixXor, encEsc, encInStr, encScalar]
    bv_decide
  · simp only [blockCore, findEscaped, computeInString, prefixXor, encEsc]
    bv_decide
  · simp only [blockCore, findEscaped, computeInString, prefixXor, encEsc, encInStr]
    bv_decide
  · simp only [blockCore, findEscaped, computeInString, prefixXor, encEsc, encInStr, encScalar]
    bv_decide
  · wp_norm_goal
  · simp only [blockCore, findEscaped, encEsc]
    bv_decide
  · repeat' apply And.intro
    all_goals wp_norm_goal

private theorem keptGprsBs_sub_all : ∀ r ∈ keptGprsBs, r ∈ allGprs := by
  intro r hr
  simp only [keptGprsBs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [allGprs]

/-- **Mode 1 3-mask Stage 1A + ring swap** (`.Lbs_3mask` `0xc5c` → `0xd8c`).

    Stores `blockBsMask bytes` to `bmapAddr` (`x26 += 8`), updates the backslash-free streak
    counter `x19`, and computes `stage1BlockStep bytes st0`, pushing the structural mask into
    ring slot `n % 4` (popping the previous content into `x10`), advancing `x16` to
    `(n + 1) % 4`, and updating `x21` / `x22` / `x23`. -/
theorem bs_3mask_ring_spec (base lutBase : BitVec 64) (s : State) (F : SepProp)
    (bytes : Fin 64 → UInt8) (st0 : Stage1State) (spv bmapAddr bmOld : BitVec 64)
    (r : Fin 4 → BitVec 64) (n : Nat)
    (hpc : s.pc = base + Stage1Labels.bs_3mask) (hrun : s.status = .Running)
    (hcls : ClsVecsNobs bytes (s.readVReg128 0#5) (s.readVReg128 1#5)
      (s.readVReg128 2#5) (s.readVReg128 3#5))
    (hc : CommonConsts lutBase s)
    (hv29 : s.readVReg128 29#5 = splat8 0x5c#8) (hv30 : s.readVReg128 30#5 = splat8 0x60#8)
    (hx21 : s.readReg64 .x21 = encEsc st0.escaped)
    (hx22 : s.readReg64 .x22 = encInStr st0.inString)
    (hx23 : s.readReg64 .x23 = encScalar st0.prevWasScalar)
    (hx26 : s.readReg64 .x26 = bmapAddr)
    (hx16 : s.readReg64 .x16 = BitVec.ofNat 64 (8 * (n % 4)))
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + 0xd8c#64) s (ringMem spv r ∗ (bmapAddr ↦₆₄ bmOld) ∗ F)
      (sepPost (fun sf =>
        sf.readReg64 .x10 = r ⟨n % 4, by omega⟩ ∧
        sf.readReg64 .x16 = BitVec.ofNat 64 (8 * ((n + 1) % 4)) ∧
        sf.readReg64 .x21 = encEsc (stage1BlockStep bytes st0).2.escaped ∧
        sf.readReg64 .x22 = encInStr (stage1BlockStep bytes st0).2.inString ∧
        sf.readReg64 .x23 = encScalar (stage1BlockStep bytes st0).2.prevWasScalar ∧
        sf.readReg64 .x26 = bmapAddr + 8#64 ∧
        sf.readReg64 .x19 =
          (if hasBackslash bytes = false ∧ (stage1BlockStep bytes st0).2.escaped = false
           then s.readReg64 .x19 + 1#64 else 0#64) ∧
        CommonConsts lutBase sf ∧ sf.sp = s.sp ∧
        GprsEq keptGprsBs s sf ∧ VregsEq keptVregs s sf)
        (ringMem spv (ringSet r ⟨n % 4, by omega⟩ (stage1BlockStep bytes st0).1) ∗
          (bmapAddr ↦₆₄ blockBsMask bytes) ∗ F)) := by
  rw [← stage1BlockMath_eq_stage1BlockStep, stage1BlockMath_eq_blockCore]
  refine SepWP.seq (bs_3mask_neon_exec base s _ hpc hrun hc.v24 hc.v28 hv29 hv30) ?_
  intro sm Pm hpcm hrunm ⟨⟨m4, m20, msp, mg, mv⟩, hentm⟩
  obtain ⟨hl0, hl1, hl2⟩ := mask3Vec_lanes bytes _ _ _ _ hcls
  refine SepWP.weaken_pre (Entails.trans hentm (Entails.of_eq (by ac_rfl))) <| SepWP.seq (bs_3mask_scalar_exec base sm (ringMem spv r ∗ F)
    (packBits64 (fun i => clsM0 (bytes i).toBitVec))
    (packBits64 (fun i => clsM1 (bytes i).toBitVec))
    (packBits64 (fun i => clsM2 (bytes i).toBitVec)) st0 bmapAddr bmOld hpcm hrunm
    (by rw [m4]; exact hl0) (by rw [m4]; exact hl1) (by rw [m20]; exact hl2)
    ((mg .x21 (by simp [allGprs])).trans hx21)
    ((mg .x22 (by simp [allGprs])).trans hx22) ((mg .x23 (by simp [allGprs])).trans hx23)
    ((mg .x26 (by simp [allGprs])).trans hx26)
    ((mv 31#5 (by decide)).trans hc.v31)) ?_
  intro sn Pn hpcn hrunn ⟨⟨n10, n21, n22, n23, n26, n19, n16, nsp, ng, nv⟩, hentn⟩
  rw [packBits64_bs_eq_blockBsMask] at n19 hentn
  have h := ring_swap_gen (stage1WordsProgram base) (base + 0xd78#64) sn
    ((bmapAddr ↦₆₄ blockBsMask bytes) ∗ F) spv r n _
    (stage1_fetch base stage1_decode_0xd78) (fetchA stage1_decode_0xd7c)
    (fetchA stage1_decode_0xd80) (fetchA stage1_decode_0xd84) (fetchA stage1_decode_0xd88)
    hpcn hrunn (nsp.trans (msp.trans hsp)) halign
    (n16.trans ((mg .x16 (by simp [allGprs])).trans hx16)) n10
  rw [show base + 0xd78#64 + 20#64 = base + 0xd8c#64 by pc4] at h
  refine SepWP.weaken_pre (Entails.trans hentn (Entails.of_eq (by ac_rfl))) <| SepWP.mono h ?_
  intro sf Pf _ _ ⟨⟨f10, _, f16, fsp, _, fg, fv⟩, hentf⟩
  have hgs : GprsEq keptGprsBs s sf :=
    (mg.mono keptGprsBs_sub_all).trans (ng.trans (fg.mono keptGprsBs_sub))
  have hv : VregsEq keptVregs s sf := mv.trans (nv.trans fv)
  refine ⟨⟨f10, f16, (fg .x21 (by simp [keptGprsS])).trans n21,
    (fg .x22 (by simp [keptGprsS])).trans n22, (fg .x23 (by simp [keptGprsS])).trans n23,
    (fg .x26 (by simp [keptGprsS])).trans n26, ?_,
    hc.of_frame (hgs.mono commonConstGprs_sub_bs) (hv.mono commonConstVregs_sub),
    fsp.trans (nsp.trans msp), hgs, hv⟩, hentf⟩
  rw [fg .x19 (by simp [keptGprsS]), n19, mg .x19 (by simp [allGprs])]
  simp only [bs_or_esc_zero_iff]

/-! ## Mode 0 classification and dispatch (`.Lprocess_nobs`, `.Lnobs_slow`) -/

/-- GPRs preserved by `.Lprocess_nobs` / `.Lnobs_slow` (they only write `x14`, `x15`). -/
def dispKeptGprs : List Reg :=
  [.x0, .x1, .x2, .x16, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29,
   .x30]

/-- SIMD registers preserved on every exit of `.Lprocess_nobs`. -/
def dispKeptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 12#5, 13#5, 14#5, 15#5, 24#5, 25#5, 26#5, 27#5, 28#5, 31#5]

/-- The Mode 0 constants rewritten by `.Lnobs_slow` on the switch to Mode 1. -/
def modeVregs : List (BitVec 5) := [11#5, 29#5, 30#5]

/-- OR of the four class vectors, as reduced by `orr.16b` in `.Lprocess_nobs`. -/
def orCls (c0 c1 c2 c3 : BitVec 128) : BitVec 64 :=
  lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 0 ||| lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 1

private theorem nobs_cls_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.process_nobs) (hrun : s.status = .Running) :
    let h0 := ushr16_4 (s.readVReg128 0#5)
    let h1 := ushr16_4 (s.readVReg128 1#5)
    let h2 := ushr16_4 (s.readVReg128 2#5)
    let h3 := ushr16_4 (s.readVReg128 3#5)
    let l0 := s.readVReg128 0#5 &&& s.readVReg128 25#5
    let l1 := s.readVReg128 1#5 &&& s.readVReg128 25#5
    let l2 := s.readVReg128 2#5 &&& s.readVReg128 25#5
    let l3 := s.readVReg128 3#5 &&& s.readVReg128 25#5
    let c0 := tbl16 (s.readVReg128 27#5) h0 &&& tbl16 (s.readVReg128 26#5) l0
    let c1 := tbl16 (s.readVReg128 27#5) h1 &&& tbl16 (s.readVReg128 26#5) l1
    let c2 := tbl16 (s.readVReg128 27#5) h2 &&& tbl16 (s.readVReg128 26#5) l2
    let c3 := tbl16 (s.readVReg128 27#5) h3 &&& tbl16 (s.readVReg128 26#5) l3
    let x15 := orCls c0 c1 c2 c3 ||| s.readReg64 .x24
    SepWP (stage1WordsProgram base)
      (if (x15 &&& 0xc0c0c0c0c0c0c0c0#64) == 0#64 then base + Stage1Labels.nobs_2mask
        else base + Stage1Labels.nobs_slow) s P
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = h0 ∧ sf.readVReg128 1#5 = h1 ∧
          sf.readVReg128 2#5 = h2 ∧ sf.readVReg128 3#5 = h3 ∧
          sf.readVReg128 4#5 = l0 ∧ sf.readVReg128 5#5 = l1 ∧
          sf.readVReg128 6#5 = l2 ∧ sf.readVReg128 7#5 = l3 ∧
          sf.readVReg128 16#5 = c0 ∧ sf.readVReg128 17#5 = c1 ∧
          sf.readVReg128 18#5 = c2 ∧ sf.readVReg128 19#5 = c3 ∧
          sf.readReg64 .x15 = x15 ∧
          sf.sp = s.sp ∧ GprsEq dispKeptGprs s sf ∧ VregsEq keptVregs s sf) P) := by
  dsimp only
  change s.pc = base + 0x1a8#64 at hpc
  have := stage1_fetch base stage1_decode_0x1a8
  have := stage1_fetch base stage1_decode_0x1ac
  have := stage1_fetch base stage1_decode_0x1b0
  have := stage1_fetch base stage1_decode_0x1b4
  have := stage1_fetch base stage1_decode_0x1b8
  have := stage1_fetch base stage1_decode_0x1bc
  have := stage1_fetch base stage1_decode_0x1c0
  have := stage1_fetch base stage1_decode_0x1c4
  have := stage1_fetch base stage1_decode_0x1c8
  have := stage1_fetch base stage1_decode_0x1cc
  have := stage1_fetch base stage1_decode_0x1d0
  have := stage1_fetch base stage1_decode_0x1d4
  have := stage1_fetch base stage1_decode_0x1d8
  have := stage1_fetch base stage1_decode_0x1dc
  have := stage1_fetch base stage1_decode_0x1e0
  have := stage1_fetch base stage1_decode_0x1e4
  have := stage1_fetch base stage1_decode_0x1e8
  have := stage1_fetch base stage1_decode_0x1ec
  have := stage1_fetch base stage1_decode_0x1f0
  have := stage1_fetch base stage1_decode_0x1f4
  have := stage1_fetch base stage1_decode_0x1f8
  have := stage1_fetch base stage1_decode_0x1fc
  have := stage1_fetch base stage1_decode_0x200
  have := stage1_fetch base stage1_decode_0x204
  have := stage1_fetch base stage1_decode_0x208
  have := stage1_fetch base stage1_decode_0x20c
  have := stage1_fetch base stage1_decode_0x210
  have := stage1_fetch base stage1_decode_0x214
  have := stage1_fetch base stage1_decode_0x218
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, dispKeptGprs, keptVregs, orCls,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_and16 (base + 0x1a8#64) (base + 0x1ac#64)
  nstep2 n_and16 (base + 0x1ac#64) (base + 0x1b0#64)
  nstep2 n_and16 (base + 0x1b0#64) (base + 0x1b4#64)
  nstep2 n_and16 (base + 0x1b4#64) (base + 0x1b8#64)
  nstep1 n_ushr16_4 (base + 0x1b8#64) (base + 0x1bc#64)
  nstep1 n_ushr16_4 (base + 0x1bc#64) (base + 0x1c0#64)
  nstep1 n_ushr16_4 (base + 0x1c0#64) (base + 0x1c4#64)
  nstep1 n_ushr16_4 (base + 0x1c4#64) (base + 0x1c8#64)
  nstep2 n_tbl16 (base + 0x1c8#64) (base + 0x1cc#64)
  nstep2 n_tbl16 (base + 0x1cc#64) (base + 0x1d0#64)
  nstep2 n_tbl16 (base + 0x1d0#64) (base + 0x1d4#64)
  nstep2 n_tbl16 (base + 0x1d4#64) (base + 0x1d8#64)
  nstep2 n_tbl16 (base + 0x1d8#64) (base + 0x1dc#64)
  nstep2 n_tbl16 (base + 0x1dc#64) (base + 0x1e0#64)
  nstep2 n_tbl16 (base + 0x1e0#64) (base + 0x1e4#64)
  nstep2 n_tbl16 (base + 0x1e4#64) (base + 0x1e8#64)
  nstep2 n_and16 (base + 0x1e8#64) (base + 0x1ec#64)
  nstep2 n_and16 (base + 0x1ec#64) (base + 0x1f0#64)
  nstep2 n_and16 (base + 0x1f0#64) (base + 0x1f4#64)
  nstep2 n_and16 (base + 0x1f4#64) (base + 0x1f8#64)
  nstep2 n_orr16 (base + 0x1f8#64) (base + 0x1fc#64)
  nstep2 n_orr16 (base + 0x1fc#64) (base + 0x200#64)
  nstep2 n_orr16 (base + 0x200#64) (base + 0x204#64)
  nstepR n_fmovXD (base + 0x204#64) (base + 0x208#64)
  nstepR n_umovD1 (base + 0x208#64) (base + 0x20c#64)
  wp_step
  wp_step
  wp_step
  wp_step
  by_cases hz : ((lane64 (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 0#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 0#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 1#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 1#5 &&& s.readVReg128 25#5) |||
        (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 2#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 2#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 3#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 3#5 &&& s.readVReg128 25#5))) 0 |||
      lane64 (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 0#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 0#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 1#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 1#5 &&& s.readVReg128 25#5) |||
        (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 2#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 2#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 3#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 3#5 &&& s.readVReg128 25#5))) 1 ||| s.readReg64 Reg.x24) &&& 0xc0c0c0c0c0c0c0c0#64) = 0#64
  · have hbeq : (((lane64 (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 0#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 0#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 1#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 1#5 &&& s.readVReg128 25#5) |||
        (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 2#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 2#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 3#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 3#5 &&& s.readVReg128 25#5))) 0 |||
      lane64 (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 0#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 0#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 1#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 1#5 &&& s.readVReg128 25#5) |||
        (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 2#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 2#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 3#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 3#5 &&& s.readVReg128 25#5))) 1 ||| s.readReg64 Reg.x24) &&& 0xc0c0c0c0c0c0c0c0#64) == 0#64) = true := beq_iff_eq.mpr hz
    simp only [hbeq, ↓reduceIte, not_true_eq_false]
    wp_done
  · have hbeq : (((lane64 (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 0#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 0#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 1#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 1#5 &&& s.readVReg128 25#5) |||
        (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 2#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 2#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 3#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 3#5 &&& s.readVReg128 25#5))) 0 |||
      lane64 (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 0#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 0#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 1#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 1#5 &&& s.readVReg128 25#5) |||
        (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 2#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 2#5 &&& s.readVReg128 25#5) |||
        tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 3#5)) &&&
          tbl16 (s.readVReg128 26#5) (s.readVReg128 3#5 &&& s.readVReg128 25#5))) 1 ||| s.readReg64 Reg.x24) &&& 0xc0c0c0c0c0c0c0c0#64) == 0#64) = false := beq_false_of_ne hz
    simp only [hbeq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    wp_done

/-- All SIMD registers `v0..v31`. -/
def allVregs : List (BitVec 5) :=
  [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5,
   16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- `dispKeptGprs` without `x19` (written to `0` on the `.Lnobs_slow` → Mode 1 transition). -/
def dispKeptGprsNo19 : List Reg :=
  [.x0, .x1, .x2, .x16, .x18, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

theorem commonConstGprs_sub_dispNo19 : ∀ r ∈ commonConstGprs, r ∈ dispKeptGprsNo19 := by
  intro r hr
  simp only [commonConstGprs, dispKeptGprsNo19, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem dispKeptGprsNo19_sub_disp : ∀ r ∈ dispKeptGprsNo19, r ∈ dispKeptGprs := by
  intro r hr
  simp only [dispKeptGprsNo19, dispKeptGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> simp

/-- Adaptive Mode-0 return threshold update on `.Lnobs_slow` (`0x54c..0x570`). -/
def nextThresh (thresh stayStart curX0 : BitVec 64) : BitVec 64 :=
  let doubled := thresh <<< 1
  let capped := if doubled.ult 64#64 then doubled else 64#64
  if (curX0 - stayStart).ult 576#64 then capped else 2#64

theorem nextThresh_bounds {thresh stayStart curX0 : BitVec 64}
    (hlo : 2 ≤ thresh.toNat) (hhi : thresh.toNat ≤ 64) :
    2 ≤ (nextThresh thresh stayStart curX0).toNat ∧
    (nextThresh thresh stayStart curX0).toNat ≤ 64 := by
  have h1 : 2#64 ≤ thresh := by rw [BitVec.le_def]; simpa using hlo
  have h2 : thresh ≤ 64#64 := by rw [BitVec.le_def]; simpa using hhi
  suffices h : 2#64 ≤ nextThresh thresh stayStart curX0 ∧
      nextThresh thresh stayStart curX0 ≤ 64#64 by
    simpa [BitVec.le_def] using h
  simp only [nextThresh]
  bv_decide

/-- Unsigned minimum of two 64-bit values (`cmp a, b; csel ..., a, b, lo`). -/
def minU (a b : BitVec 64) : BitVec 64 :=
  if a.ult b then a else b

/-- `.Lnobs_slow` threshold update (`0x54c` → `0x574`). -/
private theorem nobs_slow_thresh_exec (base : BitVec 64) (s : State) (F : SepProp)
    (spv thresh stayStart : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.nobs_slow) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + 0x574#64) s
      (((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stayStart) ∗ F)
      (sepPost (fun sf =>
          sf.readReg64 .x15 = s.readReg64 .x15 ∧
          sf.sp = s.sp ∧ GprsEq dispKeptGprs s sf ∧ VregsEq allVregs s sf)
        (((spv + 48#64) ↦₆₄ nextThresh thresh stayStart (s.readReg64 .x0)) ∗
          ((spv + 56#64) ↦₆₄ stayStart) ∗ F)) := by
  change s.pc = base + 0x54c#64 at hpc
  have := stage1_fetch base stage1_decode_0x54c
  have := stage1_fetch base stage1_decode_0x550
  have := stage1_fetch base stage1_decode_0x554
  have := stage1_fetch base stage1_decode_0x558
  have := stage1_fetch base stage1_decode_0x55c
  have := stage1_fetch base stage1_decode_0x560
  have := stage1_fetch base stage1_decode_0x564
  have := stage1_fetch base stage1_decode_0x568
  have := stage1_fetch base stage1_decode_0x56c
  have := stage1_fetch base stage1_decode_0x570
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, dispKeptGprs, allVregs, nextThresh,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  sym_block
  wp_done

/-- `.Lnobs_slow` non-ASCII tail (`0x574` → `.Lenter_utf8_nobs`). -/
private theorem nobs_slow_utf8_tail_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x574#64) (hrun : s.status = .Running)
    (hnz : (s.readReg64 .x15 &&& 0x8080808080808080#64) ≠ 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.enter_utf8_nobs) s P
      (sepPost (fun sf =>
          sf.sp = s.sp ∧ GprsEq allGprs s sf ∧ VregsEq allVregs s sf) P) := by
  have := stage1_fetch base stage1_decode_0x574
  have := stage1_fetch base stage1_decode_0x578
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allGprs, allVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  have hbeq : ((s.readReg64 .x15 &&& 0x8080808080808080#64) == 0#64) = false := beq_false_of_ne hnz
  simp only [hbeq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
  wp_done

/-- `.Lnobs_slow` backslash-only tail (`0x574` → `.Lbs_3mask`): records `bs_start` minimum,
    resets streak `x19 := 0`, loads Mode 1 constants, moves `v16..v19` to `v0..v3`, and jumps. -/
private theorem nobs_slow_bs_tail_exec (base : BitVec 64) (s : State) (F : SepProp)
    (spv extra bsStart : BitVec 64)
    (hpc : s.pc = base + 0x574#64) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hz : (s.readReg64 .x15 &&& 0x8080808080808080#64) = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_3mask) s
      (((spv + 40#64) ↦₆₄ extra) ∗ ((extra + 8#64) ↦₆₄ bsStart) ∗ F)
      (sepPost (fun sf =>
          sf.readReg64 .x19 = 0#64 ∧
          sf.readVReg128 29#5 = splat8 0x5c#8 ∧ sf.readVReg128 30#5 = splat8 0x60#8 ∧
          sf.readVReg128 11#5 = splat32 64#32 ∧
          sf.readVReg128 0#5 = s.readVReg128 16#5 ∧ sf.readVReg128 1#5 = s.readVReg128 17#5 ∧
          sf.readVReg128 2#5 = s.readVReg128 18#5 ∧ sf.readVReg128 3#5 = s.readVReg128 19#5 ∧
          sf.sp = s.sp ∧ GprsEq dispKeptGprsNo19 s sf ∧ VregsEq dispKeptVregs s sf)
        (((spv + 40#64) ↦₆₄ extra) ∗
          ((extra + 8#64) ↦₆₄ minU bsStart ((lane32 (s.readVReg128 14#5) 0 + 256#32).zeroExtend 64)) ∗ F)) := by
  have := stage1_fetch base stage1_decode_0x574
  have := stage1_fetch base stage1_decode_0x578
  have hf57c := stage1_fetch base stage1_decode_0x57c
  have := stage1_fetch base stage1_decode_0x580
  have := stage1_fetch base stage1_decode_0x584
  have := stage1_fetch base stage1_decode_0x588
  have := stage1_fetch base stage1_decode_0x58c
  have := stage1_fetch base stage1_decode_0x590
  have := stage1_fetch base stage1_decode_0x594
  have := stage1_fetch base stage1_decode_0x598
  have := stage1_fetch base stage1_decode_0x59c
  have := stage1_fetch base stage1_decode_0x5a0
  have := stage1_fetch base stage1_decode_0x5a4
  have := stage1_fetch base stage1_decode_0x5a8
  have := stage1_fetch base stage1_decode_0x5ac
  have := stage1_fetch base stage1_decode_0x5b0
  have := stage1_fetch base stage1_decode_0x5b4
  have := stage1_fetch base stage1_decode_0x5b8
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, dispKeptGprsNo19, dispKeptVregs, minU,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  wp_step
  wp_step
  refine h_fmovWS (.gpr 9#5) (pc' := base + 0x580#64) (by wp_norm_lhs) (by wp_norm_lhs) hf57c rfl
    (by wp_norm_lhs) (by pc4) ?_
  sym_block
  rw [← State.setMem_setPC]
  nstep0 n_movi16b (base + 0x59c#64) (base + 0x5a0#64)
  nstep0 n_movi16b (base + 0x5a0#64) (base + 0x5a4#64)
  nstep0 n_movi4s (base + 0x5a4#64) (base + 0x5a8#64)
  nstep1 n_mov16 (base + 0x5a8#64) (base + 0x5ac#64)
  nstep1 n_mov16 (base + 0x5ac#64) (base + 0x5b0#64)
  nstep1 n_mov16 (base + 0x5b0#64) (base + 0x5b4#64)
  nstep1 n_mov16 (base + 0x5b4#64) (base + 0x5b8#64)
  wp_step
  wp_done

/-! ### The non-ASCII / backslash tests on the class vectors -/

theorem eq_zero_iff_lanes (v : BitVec 128) : v = 0#128 ↔ ∀ i : Fin 16, lane8 v i = 0#8 := by
  constructor
  · rintro rfl i; simp [lane8]
  · intro h
    exact eq_of_lane8_eq (fun i => by rw [h i]; simp [lane8])

/-- A per-byte property `Q` of the class bytes holds on all 64 bytes iff the four class vectors
    masked with `splat8 k` vanish. -/
private theorem cls_lanes_zero_iff (bytes : Fin 64 → UInt8) (c0 c1 c2 c3 : BitVec 128)
    (hcls : ClsVecsNobs bytes c0 c1 c2 c3) (k : BitVec 8) (Q : UInt8 → Prop)
    (hq : ∀ b : UInt8, (dualNibbleClsNobs b.toBitVec &&& k = 0#8) ↔ Q b) :
    (c0 &&& splat8 k = 0#128 ∧ c1 &&& splat8 k = 0#128 ∧
      c2 &&& splat8 k = 0#128 ∧ c3 &&& splat8 k = 0#128) ↔ ∀ i : Fin 64, Q (bytes i) := by
  simp only [eq_zero_iff_lanes, lane8_and, lane8_splat8, hcls.c0, hcls.c1, hcls.c2, hcls.c3, hq]
  constructor
  · rintro ⟨z0, z1, z2, z3⟩ ⟨j, hj⟩
    have hd : j / 16 = 0 ∨ j / 16 = 1 ∨ j / 16 = 2 ∨ j / 16 = 3 := by omega
    rcases hd with hd | hd | hd | hd
    · have := z0 ⟨j % 16, by omega⟩
      rwa [show (⟨j % 16, by omega⟩ : Fin 64) = ⟨j, hj⟩ from Fin.ext (by dsimp; omega)] at this
    · have := z1 ⟨j % 16, by omega⟩
      rwa [show (⟨16 + j % 16, by omega⟩ : Fin 64) = ⟨j, hj⟩ from Fin.ext (by dsimp; omega)] at this
    · have := z2 ⟨j % 16, by omega⟩
      rwa [show (⟨32 + j % 16, by omega⟩ : Fin 64) = ⟨j, hj⟩ from Fin.ext (by dsimp; omega)] at this
    · have := z3 ⟨j % 16, by omega⟩
      rwa [show (⟨48 + j % 16, by omega⟩ : Fin 64) = ⟨j, hj⟩ from Fin.ext (by dsimp; omega)] at this
  · intro h
    exact ⟨fun i => h _, fun i => h _, fun i => h _, fun i => h _⟩

private theorem orCls_split (A B C D : BitVec 128) (k : BitVec 8) :
    (orCls A B C D &&& (k ++ k ++ k ++ k ++ k ++ k ++ k ++ k) = 0#64) ↔
      (A &&& splat8 k = 0#128 ∧ B &&& splat8 k = 0#128 ∧
       C &&& splat8 k = 0#128 ∧ D &&& splat8 k = 0#128) := by
  simp only [orCls, lane64, splat8, Fin.val_zero, Fin.val_one, Nat.reduceMul]
  bv_decide

/-- `tst x15, #0x8080808080808080` on the OR of the class vectors: zero iff no non-ASCII byte. -/
theorem nonAscii_test_iff (bytes : Fin 64 → UInt8) (c0 c1 c2 c3 : BitVec 128)
    (hcls : ClsVecsNobs bytes c0 c1 c2 c3) :
    (orCls c0 c1 c2 c3 &&& 0x8080808080808080#64 = 0#64) ↔ hasNonAscii bytes = false := by
  have hq : ∀ b : UInt8, (dualNibbleClsNobs b.toBitVec &&& 0x80#8 = 0#8) ↔ b ≤ 0x7f := by
    have h : ∀ x : BitVec 8, (dualNibbleClsNobs x &&& 0x80#8 = 0#8) ↔ x.toNat ≤ 127 := by
      decide
    intro b
    rw [UInt8.le_iff_toNat_le]
    exact h b.toBitVec
  rw [show (0x8080808080808080#64) = (0x80#8 ++ 0x80#8 ++ 0x80#8 ++ 0x80#8 ++ 0x80#8 ++
    0x80#8 ++ 0x80#8 ++ 0x80#8) from rfl, orCls_split, hasNonAscii_eq_false_iff]
  exact cls_lanes_zero_iff bytes c0 c1 c2 c3 hcls _ _ hq

/-- `tst x15, #0x4040404040404040` on the OR of the class vectors: zero iff no backslash. -/
theorem backslash_test_iff (bytes : Fin 64 → UInt8) (c0 c1 c2 c3 : BitVec 128)
    (hcls : ClsVecsNobs bytes c0 c1 c2 c3) :
    (orCls c0 c1 c2 c3 &&& 0x4040404040404040#64 = 0#64) ↔ hasBackslash bytes = false := by
  have hq : ∀ b : UInt8, (dualNibbleClsNobs b.toBitVec &&& 0x40#8 = 0#8) ↔ b ≠ 0x5c := by
    intro b
    have hx := (dualNibbleNobs_exact b).2.2.2.2.2.2.2
    constructor
    · intro hz heq
      rw [hz, heq] at hx
      exact absurd hx (by decide)
    · intro hne
      have hbf : (b == 0x5c) = false := beq_false_of_ne hne
      rw [hbf] at hx
      simpa [bne_iff_ne] using hx
  rw [show (0x4040404040404040#64) = (0x40#8 ++ 0x40#8 ++ 0x40#8 ++ 0x40#8 ++ 0x40#8 ++
    0x40#8 ++ 0x40#8 ++ 0x40#8) from rfl, orCls_split, hasBackslash_eq_false_iff]
  exact cls_lanes_zero_iff bytes c0 c1 c2 c3 hcls _ _ hq

/-- `tst x15, #0xc0c0c0c0c0c0c0c0`: zero iff the block is ASCII and has no backslash. -/
theorem cls_test_iff (bytes : Fin 64 → UInt8) (c0 c1 c2 c3 : BitVec 128)
    (hcls : ClsVecsNobs bytes c0 c1 c2 c3) :
    (orCls c0 c1 c2 c3 &&& 0xc0c0c0c0c0c0c0c0#64 = 0#64) ↔
      (hasNonAscii bytes = false ∧ hasBackslash bytes = false) := by
  rw [← nonAscii_test_iff bytes _ _ _ _ hcls, ← backslash_test_iff bytes _ _ _ _ hcls]
  generalize orCls c0 c1 c2 c3 = x
  constructor
  · intro h; constructor <;> bv_decide
  · rintro ⟨h1, h2⟩; bv_decide

theorem commonConstGprs_sub_disp : ∀ r ∈ commonConstGprs, r ∈ dispKeptGprs := by
  intro r hr
  simp only [commonConstGprs, dispKeptGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem dispKeptGprs_sub_all : ∀ r ∈ dispKeptGprs, r ∈ allGprs := by
  intro r hr
  simp only [dispKeptGprs, allGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp

/-- **Mode 0 classification and dispatch** (`.Lprocess_nobs` `0x1a8`).

    From the raw block `bytes` in `v0..v3` (with `x24 = 0`, no pending UTF-8 state), computes
    the nibble vectors (`v0..v3` high, `v4..v7` low) and the class vectors
    `ClsVecsNobs bytes` (`v16..v19`), ORs them into `x15` and dispatches:
    * ASCII without backslash → `.Lnobs_2mask` (`0x21c`), class vectors in `v16..v19`;
    * ASCII with a backslash → via `.Lnobs_slow` (updating threshold `[sp + 48]` and
      `bs_start` `[extra + 8]`, resetting `x19 := 0`) to `.Lbs_3mask` (`0xc5c`);
    * non-ASCII → via `.Lnobs_slow` (updating threshold `[sp + 48]`) to `.Lenter_utf8_nobs` (`0x5bc`). -/
theorem nobs_cls_dispatch_spec (base lutBase : BitVec 64) (s : State) (F : SepProp)
    (bytes : Fin 64 → UInt8) (spv extra thresh stayStart bsStart : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.process_nobs) (hrun : s.status = .Running)
    (hraw : RawBlockVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5)
      (s.readVReg128 2#5) (s.readVReg128 3#5))
    (hc : CommonConsts lutBase s) (hx24 : s.readReg64 .x24 = 0#64)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    let newThresh := if hasNonAscii bytes || hasBackslash bytes then
        nextThresh thresh stayStart (s.readReg64 .x0) else thresh
    let newBsStart := if !hasNonAscii bytes && hasBackslash bytes then
        minU bsStart ((lane32 (s.readVReg128 14#5) 0 + 256#32).zeroExtend 64) else bsStart
    SepWP (stage1WordsProgram base)
      (if hasNonAscii bytes then base + Stage1Labels.enter_utf8_nobs
        else if hasBackslash bytes then base + Stage1Labels.bs_3mask
        else base + Stage1Labels.nobs_2mask) s
      (((spv + 40#64) ↦₆₄ extra) ∗ ((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stayStart) ∗
        ((extra + 8#64) ↦₆₄ bsStart) ∗ F)
      (sepPost (fun sf =>
          CommonConsts lutBase sf ∧ sf.sp = s.sp ∧
          GprsEq dispKeptGprsNo19 s sf ∧ VregsEq dispKeptVregs s sf ∧
          (if hasNonAscii bytes then
            sf.readReg64 .x19 = s.readReg64 .x19 ∧
            NibbleVecs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5) (sf.readVReg128 2#5)
              (sf.readVReg128 3#5) (sf.readVReg128 4#5) (sf.readVReg128 5#5)
              (sf.readVReg128 6#5) (sf.readVReg128 7#5) ∧
            VregsEq modeVregs s sf
          else if hasBackslash bytes then
            sf.readReg64 .x19 = 0#64 ∧
            ClsVecsNobs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5)
              (sf.readVReg128 2#5) (sf.readVReg128 3#5) ∧
            sf.readVReg128 29#5 = splat8 0x5c#8 ∧ sf.readVReg128 30#5 = splat8 0x60#8 ∧
            sf.readVReg128 11#5 = splat32 64#32
          else
            sf.readReg64 .x19 = s.readReg64 .x19 ∧
            ClsVecsNobs bytes (sf.readVReg128 16#5) (sf.readVReg128 17#5)
              (sf.readVReg128 18#5) (sf.readVReg128 19#5) ∧
            NibbleVecs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5) (sf.readVReg128 2#5)
              (sf.readVReg128 3#5) (sf.readVReg128 4#5) (sf.readVReg128 5#5)
              (sf.readVReg128 6#5) (sf.readVReg128 7#5) ∧
            VregsEq modeVregs s sf))
        (((spv + 40#64) ↦₆₄ extra) ∗ ((spv + 48#64) ↦₆₄ newThresh) ∗ ((spv + 56#64) ↦₆₄ stayStart) ∗
          ((extra + 8#64) ↦₆₄ newBsStart) ∗ F)) := by
  dsimp only
  have hnib : NibbleVecs bytes (ushr16_4 (s.readVReg128 0#5)) (ushr16_4 (s.readVReg128 1#5))
      (ushr16_4 (s.readVReg128 2#5)) (ushr16_4 (s.readVReg128 3#5))
      (s.readVReg128 0#5 &&& s.readVReg128 25#5) (s.readVReg128 1#5 &&& s.readVReg128 25#5)
      (s.readVReg128 2#5 &&& s.readVReg128 25#5) (s.readVReg128 3#5 &&& s.readVReg128 25#5) :=
    { hi0 := fun i => by rw [lane8_ushr16_4, hraw.b0 i]
      hi1 := fun i => by rw [lane8_ushr16_4, hraw.b1 i]
      hi2 := fun i => by rw [lane8_ushr16_4, hraw.b2 i]
      hi3 := fun i => by rw [lane8_ushr16_4, hraw.b3 i]
      lo0 := fun i => by rw [lane8_and, hc.v25, lane8_splat8, hraw.b0 i]
      lo1 := fun i => by rw [lane8_and, hc.v25, lane8_splat8, hraw.b1 i]
      lo2 := fun i => by rw [lane8_and, hc.v25, lane8_splat8, hraw.b2 i]
      lo3 := fun i => by rw [lane8_and, hc.v25, lane8_splat8, hraw.b3 i] }
  have hclsM : ClsVecsNobs bytes (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 0#5)) &&&
        tbl16 (s.readVReg128 26#5) (s.readVReg128 0#5 &&& s.readVReg128 25#5))
      (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 1#5)) &&&
        tbl16 (s.readVReg128 26#5) (s.readVReg128 1#5 &&& s.readVReg128 25#5))
      (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 2#5)) &&&
        tbl16 (s.readVReg128 26#5) (s.readVReg128 2#5 &&& s.readVReg128 25#5))
      (tbl16 (s.readVReg128 27#5) (ushr16_4 (s.readVReg128 3#5)) &&&
        tbl16 (s.readVReg128 26#5) (s.readVReg128 3#5 &&& s.readVReg128 25#5)) := by
    rw [hc.v26, hc.v27]; exact ClsVecsNobs.of_nibbles hnib
  have hexec := nobs_cls_exec base s
    (((spv + 40#64) ↦₆₄ extra) ∗ ((spv + 48#64) ↦₆₄ thresh) ∗ ((spv + 56#64) ↦₆₄ stayStart) ∗
      ((extra + 8#64) ↦₆₄ bsStart) ∗ F) hpc hrun
  dsimp only at hexec
  rw [hx24, BitVec.or_zero] at hexec
  have hiff := cls_test_iff bytes _ _ _ _ hclsM
  have hiff8 := nonAscii_test_iff bytes _ _ _ _ hclsM
  cases hna : hasNonAscii bytes with
  | false =>
    cases hbs : hasBackslash bytes with
    | false =>
      have hz := hiff.mpr ⟨hna, hbs⟩
      simp only [beq_iff_eq.mpr hz, ↓reduceIte] at hexec
      simp only [Bool.false_eq_true, Bool.or_self, Bool.and_false, ↓reduceIte]
      refine SepWP.mono hexec ?_
      intro sf Pf _ _ ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e16, e17, e18, e19, _, esp, eg, ev⟩, hent⟩
      refine ⟨⟨hc.of_frame (eg.mono commonConstGprs_sub_disp) (ev.mono (by decide)), esp,
        eg.mono dispKeptGprsNo19_sub_disp, ev.mono (by decide),
        eg .x19 (by simp [dispKeptGprs]), ?_, ?_, ev.mono (by decide)⟩, hent⟩
      · rw [e16, e17, e18, e19]; exact hclsM
      · rw [e0, e1, e2, e3, e4, e5, e6, e7]; exact hnib
    | true =>
      have hz := mt hiff.mp (fun h => by rw [hbs] at h; exact absurd h.2 (by decide))
      simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte] at hexec
      simp only [Bool.false_eq_true, Bool.or_true, Bool.not_false, Bool.true_and, ↓reduceIte]
      refine SepWP.seq hexec ?_
      intro sm Pm hpcm hrunm
        ⟨⟨_, _, _, _, _, _, _, _, m16, m17, m18, m19, m15, msp, mg, mv⟩, hentm⟩
      refine SepWP.weaken_pre (Entails.trans hentm (Entails.of_eq (by ac_rfl))) <| SepWP.seq (nobs_slow_thresh_exec base sm
        (((spv + 40#64) ↦₆₄ extra) ∗ ((extra + 8#64) ↦₆₄ bsStart) ∗ F)
        spv thresh stayStart hpcm hrunm (msp.trans hsp) halign) ?_
      intro st Pt hpct hrunt ⟨⟨t15, tsp, tg, tv⟩, hentt⟩
      rw [mg .x0 (by simp [dispKeptGprs])] at hentt
      refine SepWP.weaken_pre (Entails.trans hentt (Entails.of_eq (by ac_rfl))) <| SepWP.mono (nobs_slow_bs_tail_exec base st
        (((spv + 48#64) ↦₆₄ nextThresh thresh stayStart (s.readReg64 .x0)) ∗
          ((spv + 56#64) ↦₆₄ stayStart) ∗ F)
        spv extra bsStart hpct hrunt (tsp.trans (msp.trans hsp)) halign
        (by rw [t15, m15]; exact hiff8.mpr hna)) ?_
      intro sf Pf _ _ ⟨⟨f19, f29, f30, f11, f0, f1, f2, f3, fsp, fg, fv⟩, hentf⟩
      have hv14 : st.readVReg128 14#5 = s.readVReg128 14#5 :=
        (tv 14#5 (by decide)).trans (mv 14#5 (by decide))
      rw [hv14] at hentf
      have hg : GprsEq dispKeptGprsNo19 s sf :=
        ((mg.trans tg).mono dispKeptGprsNo19_sub_disp).trans fg
      have hv : VregsEq dispKeptVregs s sf :=
        ((mv.mono (by decide)).trans (tv.mono (by decide))).trans fv
      refine ⟨⟨hc.of_frame (hg.mono commonConstGprs_sub_dispNo19) (hv.mono (by decide)),
        fsp.trans (tsp.trans msp), hg, hv, f19, ?_, f29, f30, f11⟩,
        Entails.trans hentf (Entails.of_eq (by ac_rfl))⟩
      rw [f0, f1, f2, f3, tv 16#5 (by decide), tv 17#5 (by decide),
        tv 18#5 (by decide), tv 19#5 (by decide), m16, m17, m18, m19]
      exact hclsM
  | true =>
    have hz := mt hiff.mp (fun h => by rw [hna] at h; exact absurd h.1 (by decide))
    have hz8 := mt hiff8.mp (fun h => by rw [hna] at h; exact absurd h (by decide))
    simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte] at hexec
    simp only [Bool.true_or, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine SepWP.seq hexec ?_
    intro sm Pm hpcm hrunm
      ⟨⟨m0, m1, m2, m3, m4, m5, m6, m7, _, _, _, _, m15, msp, mg, mv⟩, hentm⟩
    refine SepWP.weaken_pre (Entails.trans hentm (Entails.of_eq (by ac_rfl))) <| SepWP.seq (nobs_slow_thresh_exec base sm
      (((spv + 40#64) ↦₆₄ extra) ∗ ((extra + 8#64) ↦₆₄ bsStart) ∗ F)
      spv thresh stayStart hpcm hrunm (msp.trans hsp) halign) ?_
    intro st Pt hpct hrunt ⟨⟨t15, tsp, tg, tv⟩, hentt⟩
    rw [mg .x0 (by simp [dispKeptGprs])] at hentt
    refine SepWP.weaken_pre hentt ?_
    refine SepWP.mono (nobs_slow_utf8_tail_exec base st _ hpct hrunt
      (by rw [t15, m15]; exact hz8)) ?_
    intro sf Pf _ _ ⟨⟨fsp, fg, fv⟩, hentf⟩
    have hgAll : GprsEq dispKeptGprs s sf := (mg.trans tg).trans (fg.mono dispKeptGprs_sub_all)
    have hv : VregsEq dispKeptVregs s sf :=
      ((mv.mono (by decide)).trans (tv.mono (by decide))).trans (fv.mono (by decide))
    refine ⟨⟨hc.of_frame (hgAll.mono commonConstGprs_sub_disp) (hv.mono (by decide)),
      fsp.trans (tsp.trans msp), hgAll.mono dispKeptGprsNo19_sub_disp, hv,
      hgAll .x19 (by simp [dispKeptGprs]), ?_,
      ((mv.mono (by decide)).trans (tv.mono (by decide))).trans (fv.mono (by decide))⟩,
      Entails.trans hentf (Entails.of_eq (by ac_rfl))⟩
    rw [fv 0#5 (by decide), fv 1#5 (by decide), fv 2#5 (by decide), fv 3#5 (by decide),
      fv 4#5 (by decide), fv 5#5 (by decide), fv 6#5 (by decide), fv 7#5 (by decide),
      tv 0#5 (by decide), tv 1#5 (by decide), tv 2#5 (by decide), tv 3#5 (by decide),
      tv 4#5 (by decide), tv 5#5 (by decide), tv 6#5 (by decide), tv 7#5 (by decide),
      m0, m1, m2, m3, m4, m5, m6, m7]
    exact hnib

end SimdJson.Proofs.Stage1AAsm
