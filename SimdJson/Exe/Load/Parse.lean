import ProofLib.Process.FastParse
import SimdJson.Exe.Statement

/-!
# The file parses (`SimdJson.Exe.Load`)

One kernel evaluation of `fastParse elf`: the image has the entry, break start and two segments
we expect, the segments' bytes are slices of the file, and it is well formed.
-/

namespace SimdJson.Exe.Load

open Arm64 Arm64.Process

/-- Byte-list equality as a `Bool`, cheap for the kernel. -/
def ld_eqb : List (BitVec 8) → List (BitVec 8) → Bool
  | [], [] => true
  | a :: as, b :: bs => a.toNat.beq b.toNat && ld_eqb as bs
  | _, _ => false

theorem ld_eqb_sound : ∀ (l₁ l₂ : List (BitVec 8)), ld_eqb l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [ld_eqb, Bool.and_eq_true] at h
    rw [BitVec.toNat_inj.mp (Nat.eq_of_beq_eq_true h.1), ld_eqb_sound as bs h.2]
  | [], _ :: _, h => by simp [ld_eqb] at h
  | _ :: _, [], h => by simp [ld_eqb] at h

/-- The code segment's bytes: 16 KiB of the file from offset `0x1000`. -/
def codeBytes : List (BitVec 8) := (elf.drop 0x1000).take 16384
/-- The read-only segment's bytes: 40 KiB of the file from offset `0x5000`. -/
def roBytes : List (BitVec 8) := (elf.drop 0x5000).take 40960

def permEqb (p q : Perm) : Bool :=
  p.r == q.r && p.w == q.w && p.x == q.x && p.lazyFree == q.lazyFree && p.anon == q.anon

/-- What we check about one parse. -/
def imgCheck (img : ElfImage) : Bool :=
  img.entry.toNat == 0x400000 && img.brkStart.toNat == 0x40e000 && fastWellFormed img &&
  match img.segments with
  | [c, r] =>
    c.start.toNat == 0x400000 && permEqb c.perm Perm.rx && ld_eqb c.bytes codeBytes &&
    r.start.toNat == 0x404000 && permEqb r.perm Perm.ro && ld_eqb r.bytes roBytes
  | _ => false

def parseCheck : Bool :=
  match fastParse elf with
  | .ok img => imgCheck img
  | .error _ => false

set_option maxRecDepth 100000 in
theorem parseCheck_true : parseCheck = true := by decide +kernel

theorem permEqb_eq {p q : Perm} (h : permEqb p q = true) : p = q := by
  cases p; cases q; simp only [permEqb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h; subst h1 h2 h3 h4 h5; rfl

/-- **The file parses**, to an image with the entry, break start and segments we expect. -/
theorem parse_facts : ∃ img : ElfImage, ElfImage.parse elf = .ok img ∧
    img.entry = 0x400000#64 ∧ img.brkStart = 0x40e000#64 ∧ img.WellFormed = true ∧
    ∃ c r : Snapshot.Region, img.segments = [c, r] ∧
      c.start = 0x400000#64 ∧ c.perm = Perm.rx ∧ c.bytes = codeBytes ∧
      r.start = 0x404000#64 ∧ r.perm = Perm.ro ∧ r.bytes = roBytes := by
  have h := parseCheck_true
  unfold parseCheck at h
  split at h
  · rename_i img himg
    refine ⟨img, ElfImage.parse_of_fastParse himg, ?_⟩
    unfold imgCheck at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨he, hb⟩, hwf⟩, hs⟩ := h
    refine ⟨BitVec.eq_of_toNat_eq he, BitVec.eq_of_toNat_eq hb, by rwa [← fastWellFormed_eq], ?_⟩
    split at hs
    · rename_i c r hcr
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
      exact ⟨c, r, hcr, BitVec.eq_of_toNat_eq h1, permEqb_eq h2, ld_eqb_sound _ _ h3,
        BitVec.eq_of_toNat_eq h4, permEqb_eq h5, ld_eqb_sound _ _ h6⟩
    · exact absurd hs (by simp)
  · exact absurd h (by simp)

theorem elf_length : elf.length = 61440 := by decide +kernel

theorem codeBytes_length : codeBytes.length = 16384 := by
  simp [codeBytes, elf_length]

theorem roBytes_length : roBytes.length = 40960 := by
  simp [roBytes, elf_length]

end SimdJson.Exe.Load
