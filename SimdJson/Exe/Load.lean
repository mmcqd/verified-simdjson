import ProofLib.StdStartup.StackInit
import SimdJson.Exe.Interface
import SimdJson.Exe.Load.Parse

/-!
# The file loads: `LoadStatement`

`Load/Parse.lean` evaluates the parser once (in the kernel): the file is a well-formed image
with entry `0x400000`, break start `0x40e000`, a code segment (`r-x`, 16 KiB from file offset
`0x1000`) at `0x400000` and a read-only segment (`r--`, 40 KiB from `0x5000`) at `0x404000`.
Here the library's loader theorem (`loadState_ok_initialStackInfo`) gives the initial state for
every valid start, and `FileContentsStatement` says what is in the two segments.
-/

namespace SimdJson.Exe.Load

open Arm64 Arm64.Process ProofLib ProofLib.StdStartup SimdJson.Generated SimdJson.Format
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Bytes)

theorem codeWords_length : exeCodeWords.length = 3902 := by decide +kernel

/-- Bytes `off …` of segment `k` are in memory after loading (with the segment's permission). -/
theorem ld_holds {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) (k : Nat) (seg : Snapshot.Region)
    (hk : img.segments[k]? = some seg)
    (hpre : (img.segments.take k).all (Snapshot.Below seg.start) = true)
    (hwrap : seg.start.toNat + seg.bytes.length ≤ 2 ^ 64)
    (off : Nat) (bs : List (BitVec 8)) (hbs : (seg.bytes.drop off).take bs.length = bs) :
    Obj.HoldsBytes s0.mem (seg.start + BitVec.ofNat 64 off) bs (fun _ => seg.perm.rwx) := by
  obtain ⟨hidx, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  exact ElfImage.holdsBytes_of_segment_slice img hload k hidx hpre hwrap off bs hbs

theorem ld_and15 (x : BitVec 64) (h : x.toNat % 16 = 0) : x &&& 0xf#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem tableBytes_length : (Stage2Tables.tableBytes.map UInt8.toBitVec).length = 13392 := by
  simp [Stage2Tables.tableBytes, Stage2Tables.size]

end SimdJson.Exe.Load

namespace SimdJson.Exe

open Arm64 Arm64.Process ProofLib ProofLib.StdStartup SimdJson.Generated SimdJson.Format
open SimdJson.Proofs.FlattenAsm (stage1LutMem u32Bytes)
open SimdJson.Exe.Load

/-- **The file loads.** -/
theorem load : LoadStatement := by
  intro ⟨hfc1, hfc2, hfc3⟩
  obtain ⟨img, hparse, hentry, hbrkS, hwf, c, r, hsegs, hcs, hcp, hcb, hrs, hrp, hrb⟩ := parse_facts
  refine ⟨img, hparse, fun inputs hvalid => ?_⟩
  have hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN := by rw [hbrkS]; unfold STACK_BASE_MIN; decide
  obtain ⟨s0, hload, info⟩ := loadState_ok_initialStackInfo img hwf hvalid hbrk
  refine ⟨s0, hload, ?_⟩
  -- the two segments in memory
  have hk0 : img.segments[0]? = some c := by rw [hsegs]; rfl
  have hk1 : img.segments[1]? = some r := by rw [hsegs]; rfl
  have hpre0 : (img.segments.take 0).all (Snapshot.Below c.start) = true := by rw [hsegs]; rfl
  have hpre1 : (img.segments.take 1).all (Snapshot.Below r.start) = true := by
    rw [hsegs]; simp [Snapshot.Below, hcs, hrs, hcb, codeBytes_length]
  have hwrap0 : c.start.toNat + c.bytes.length ≤ 2 ^ 64 := by
    rw [hcs, hcb, codeBytes_length]; decide
  have hwrap1 : r.start.toNat + r.bytes.length ≤ 2 ^ 64 := by
    rw [hrs, hrb, roBytes_length]; decide
  -- the code
  have hcodeLen : (exeCodeWords.flatMap Program.wordToBytesLE).length = 15608 := by
    rw [← hfc1]; simp [elf_length, codeWords_length]
  have hcode := ld_holds hload 0 c hk0 hpre0 hwrap0 0 (exeCodeWords.flatMap Program.wordToBytesLE)
    (by rw [hcodeLen, hcb, codeBytes, List.drop_zero, List.take_take,
          show min 15608 16384 = 4 * exeCodeWords.length by rw [codeWords_length]; rfl]
        exact hfc1)
  rw [hcs, hcp, BitVec.add_zero] at hcode
  -- the lookup table
  have hlut := ld_holds hload 1 r hk1 hpre1 hwrap1 0 (u32Bytes 6144 SimdJson.Spec.stage1LutWord)
    (by rw [SimdJson.Proofs.FlattenAsm.u32Bytes_length, hrb, roBytes, List.drop_zero,
          List.take_take, show min (4 * 6144) 40960 = 4 * 6144 from rfl]
        exact hfc2)
  rw [hrs, hrp, BitVec.add_zero] at hlut
  -- Stage 2's tables
  have htab := ld_holds hload 1 r hk1 hpre1 hwrap1 0x6000 (Stage2Tables.tableBytes.map UInt8.toBitVec)
    (by rw [tableBytes_length, hrb, roBytes, List.drop_take, List.take_take, List.drop_drop]
        rw [show Stage2Tables.size = 13392 from rfl] at hfc3
        exact hfc3)
  rw [hrs, hrp, show (0x404000#64 : BitVec 64) + BitVec.ofNat 64 0x6000 = ExeLabels.tables from rfl] at htab
  -- the stack
  have hscr := (info.scratch_supportedOn (K := 4096)
    (Nat.le_trans (by decide) (Nat.le_max_left _ _))).satisfies
  rw [memRegion_eq_exists_bytes _ _ (by decide), satisfies_sepExists] at hscr
  obtain ⟨stk, hstk⟩ := hscr
  obtain ⟨hstkLen, hstk⟩ := (satisfies_pure_sepConj _ _ _).mp hstk
  exact {
    pc := by rw [info.s0_pc, hentry]
    running := info.s0_status
    sp_aligned := by rw [info.s0_sp]; exact ld_and15 _ info.sp0_align16
    brk := by rw [info.s0_brk, hbrkS]
    brkStart := by rw [info.s0_brkStart, hbrkS]
    physMem := info.s0_physMemAvail
    fs := info.s0_fs
    trace := info.s0_trace
    code := Program.CodeLoaded.intro (by decide) (by rw [show exeProgram.code.length = 15608 from hcodeLen]; decide) hcode
    memory := by
      refine ⟨stk, SepProp.emp, hstkLen, ?_⟩
      have h3 : s0.mem ⊨ ((s0.sp - BitVec.ofNat 64 stackOwned) ↦ₛ stk) ∗ SepProp.emp := by
        rw [sepConj_emp, info.s0_sp]; exact hstk
      have h2 := Satisfies.of_holdsBytes_ro htab (by rw [tableBytes_length]; decide) h3
      have h1 := Satisfies.of_holdsBytes_ro hlut
        (by rw [SimdJson.Proofs.FlattenAsm.u32Bytes_length]; decide) h2
      unfold tablesMem stage1LutMem
      rw [sepConj_assoc]
      exact h1
    heap := fun a hlo hhi =>
      info.unmapped_below_stackBaseMin (by rw [hbrkS]; exact hlo) (by unfold STACK_BASE_MIN; exact hhi) }

end SimdJson.Exe

