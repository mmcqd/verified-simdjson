import ProofLib.GenDecodes
import ProofLib.SepLogic.SymBlock.Tactic
import ProofLib.SepLogic.LoopTactics
import SimdJson.Proofs.Stage1Prog
import SimdJson.Proofs.Stage1Consts
import SimdJson.Proofs.Stage1Frame
import SimdJson.Proofs.Utf8State
import SimdJson.Generated.Stage1Labels

/-!
# UTF-8 Assembly Proofs for the 3-Mode `_simdjson_stage1_lut` Kernel

Machine-code `SepWP` proofs for all UTF-8 paths of the 3-mode Stage 1 kernel (`asm/stage1.S`):

1. `bs_utf8_step_spec`: Mode 1 `.Lprocess_bs` (`0xbe8`) → `.Lbs_after_nibbles` (`0xc2c`),
   covering both the ASCII fast path and `.Lbs_utf8_slow` (`0x1024..0x113c`, which also sets
   `x19 := -1`).
2. `enter_utf8_nobs_spec`: Mode 0→2 transition `.Lenter_utf8_nobs` (`0x5bc`) →
   `.Lutf8_nobs_do_utf8` (`0x608`), converting `Utf8Inv` into `Utf8DeferredInv` and setting `x26`.
3. `process_utf8_nobs_nibbles_spec`: Mode 2 nibble split `.Lprocess_utf8_nobs` (`0x5e8`) →
   `.Lutf8_nobs_do_utf8` (`0x608`).
4. `utf8_nobs_utf8_cls_spec`: Mode 2 UTF-8 + classification + backslash dispatch
   `.Lutf8_nobs_do_utf8` (`0x608`) → either `base + 0x744#64` (no backslash, staying in Mode 2
   with `Utf8DeferredInv`, after clearing the bitmap word and updating `x19` at `0x730..0x740`)
   or `.Lbs_3mask` (`0xc5c`, via `.Lutf8_switch_to_bs` `0xb78..0xbdc`, materializing `x24` /
   `Utf8Inv`, Mode 1 constants, the bitmap cursor `x26`, and `bs_start`).
-/

namespace SimdJson.Proofs.Utf8Asm

open Arm64 ProofLib ProofLib.ProgramReflection SimdJson.Generated
open SimdJson.Spec SimdJson.Proofs.Stage1Math
open SimdJson.Proofs.NeonSteps SimdJson.Proofs.Stage1Consts SimdJson.Proofs.Stage1Prog
open SimdJson.Proofs.Stage1Frame (GprsEq VregsEq)
open SimdJson.Proofs.Utf8State

set_option linter.literalFetch false

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0x5bc → 0x5d4, 0x5e8 → 0x740]

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0xb78 → 0xbdc, 0xbe8 → 0xc28]

set_option maxRecDepth 100000 in
gen_decodes Stage1Prog.stage1Tree stage1 [0x1024 → 0x113c]

/-! ## Part 1: Vector algebra for UTF-8 and fast-path / backslash checks -/
theorem eq_zero_iff_lanes (v : BitVec 128) : v = 0#128 ↔ ∀ i : Fin 16, lane8 v i = 0#8 := by
  constructor
  · rintro rfl i; simp [lane8]
  · intro h
    exact eq_of_lane8_eq (fun i => by rw [h i]; simp [lane8])

private theorem tbl1Hi_lanes : ∀ k, (h : k < 16) →
    lane8 utf8Tbl1HiVec ⟨k, h⟩ = utf8Tbl1Hi (BitVec.ofNat 8 k) := by decide

private theorem tbl1Lo_lanes : ∀ k, (h : k < 16) →
    lane8 utf8Tbl1LoVec ⟨k, h⟩ = utf8Tbl1Lo (BitVec.ofNat 8 k) := by decide

private theorem tbl2Hi_lanes : ∀ k, (h : k < 16) →
    lane8 utf8Tbl2HiVec ⟨k, h⟩ = utf8Tbl2Hi (BitVec.ofNat 8 k) := by decide

theorem lane8_tbl1Hi (v : BitVec 128) (i : Fin 16) :
    lane8 (tbl16 utf8Tbl1HiVec v) i = utf8Tbl1Hi (lane8 v i) := by
  rw [lane8_tbl16]
  generalize lane8 v i = x
  split
  · rename_i h
    rw [tbl1Hi_lanes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rename_i h
    have h' : ¬ x < 16#8 := by simpa [BitVec.lt_def] using h
    simp only [utf8Tbl1Hi]
    bv_decide

theorem lane8_tbl1Lo (v : BitVec 128) (i : Fin 16) :
    lane8 (tbl16 utf8Tbl1LoVec v) i = utf8Tbl1Lo (lane8 v i) := by
  rw [lane8_tbl16]
  generalize lane8 v i = x
  split
  · rename_i h
    rw [tbl1Lo_lanes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rename_i h
    have h' : ¬ x < 16#8 := by simpa [BitVec.lt_def] using h
    simp only [utf8Tbl1Lo]
    bv_decide

theorem lane8_tbl2Hi (v : BitVec 128) (i : Fin 16) :
    lane8 (tbl16 utf8Tbl2HiVec v) i = utf8Tbl2Hi (lane8 v i) := by
  rw [lane8_tbl16]
  generalize lane8 v i = x
  split
  · rename_i h
    rw [tbl2Hi_lanes, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rename_i h
    have h' : ¬ x < 16#8 := by simpa [BitVec.lt_def] using h
    simp only [utf8Tbl2Hi]
    bv_decide

theorem lane8_ext16_cat (a b : BitVec 128) (imm : BitVec 4) (i : Fin 16) :
    lane8 (ext16 a b imm) i =
      if i.val + imm.toNat < 16 then laneN a (i.val + imm.toNat)
      else laneN b (i.val + imm.toNat - 16) := by
  rw [lane8_ext16]
  by_cases h : i.val + imm.toNat < 16 <;> simp [h, lane8_eq_laneN]

/-- `A` bytes of a chunk from its high-nibble and low-nibble vectors: `tbl(v8, h) & tbl(v9, l)`. -/
def aVNib (h l : BitVec 128) : BitVec 128 :=
  tbl16 utf8Tbl1HiVec h &&& tbl16 utf8Tbl1LoVec l

/-- Error vector of one chunk, from the `A` bytes and high nibbles of the previous and the
    current chunk. -/
def errVec (aPrev aCur hPrev hCur : BitVec 128) : BitVec 128 :=
  add16 (ext16 aPrev aCur 15#4 &&& tbl16 utf8Tbl2HiVec hCur)
    (cmhi16 (ext16 hPrev hCur 14#4) (splat8 0x0d#8) |||
      cmeq16 (ext16 hPrev hCur 13#4) (splat8 0x0f#8))

theorem errVec_lane (SA SH : Nat → BitVec 8) (o : Nat) (aPrev aCur hPrev hCur : BitVec 128)
    (ha15 : laneN aPrev 15 = SA (o + 15))
    (haC : ∀ k, k < 16 → laneN aCur k = SA (o + 16 + k))
    (hhP : ∀ k, 13 ≤ k → k < 16 → laneN hPrev k = SH (o + k))
    (hhC : ∀ k, k < 16 → laneN hCur k = SH (o + 16 + k)) (i : Fin 16) :
    lane8 (errVec aPrev aCur hPrev hCur) i =
      (SA (o + i.val + 15) &&& utf8Tbl2Hi (SH (o + i.val + 16))) +
        ((if SH (o + i.val + 14) > 13#8 then 0xff#8 else 0x00#8) |||
         (if SH (o + i.val + 13) == 15#8 then 0xff#8 else 0x00#8)) := by
  have hi := i.isLt
  have e15 : lane8 (ext16 aPrev aCur 15#4) i = SA (o + i.val + 15) := by
    rw [lane8_ext16_cat, show (15#4).toNat = 15 from rfl]
    by_cases h : i.val + 15 < 16
    · have h0 : i.val = 0 := by omega
      simp only [h0]
      exact ha15
    · simp only [h, ↓reduceIte]
      rw [haC _ (by omega)]
      congr 1; omega
  have e14 : lane8 (ext16 hPrev hCur 14#4) i = SH (o + i.val + 14) := by
    rw [lane8_ext16_cat, show (14#4).toNat = 14 from rfl]
    by_cases h : i.val + 14 < 16
    · simp only [h, ↓reduceIte]
      rw [hhP _ (by omega) h]
      congr 1
    · simp only [h, ↓reduceIte]
      rw [hhC _ (by omega)]
      congr 1; omega
  have e13 : lane8 (ext16 hPrev hCur 13#4) i = SH (o + i.val + 13) := by
    rw [lane8_ext16_cat, show (13#4).toNat = 13 from rfl]
    by_cases h : i.val + 13 < 16
    · simp only [h, ↓reduceIte]
      rw [hhP _ (by omega) h]
      congr 1
    · simp only [h, ↓reduceIte]
      rw [hhC _ (by omega)]
      congr 1; omega
  have ec : lane8 hCur i = SH (o + i.val + 16) := by
    rw [lane8_eq_laneN, hhC _ hi]
    congr 1; omega
  simp only [errVec, lane8_add16, lane8_and, lane8_or, lane8_cmhi16, lane8_cmeq16, lane8_splat8,
    lane8_tbl2Hi, e15, e14, e13, ec]
  generalize SH (o + i.val + 14) = x
  generalize SH (o + i.val + 13) = y
  generalize SA _ &&& utf8Tbl2Hi _ = z
  bv_decide

theorem laneN_hiNib (bytes : Fin 64 → UInt8) (v13 h : BitVec 128) (o : Nat)
    (hh : ∀ i : Fin 16, lane8 h i = bN bytes (o + i.val) >>> 4) (k : Nat) (hk : k < 16) :
    laneN h k = hiS v13 bytes (o + 16 + k) := by
  have hlt : ¬ o + 16 + k < 16 := by omega
  rw [← lane8_eq_laneN h ⟨k, hk⟩, hh ⟨k, hk⟩, hiS]
  simp only [hlt, ↓reduceIte]
  congr 2; omega

theorem laneN_aVNib (bytes : Fin 64 → UInt8) (aPrev : BitVec 8) (h l : BitVec 128) (o : Nat)
    (hh : ∀ i : Fin 16, lane8 h i = bN bytes (o + i.val) >>> 4)
    (hl : ∀ i : Fin 16, lane8 l i = bN bytes (o + i.val) &&& 0x0f#8)
    (k : Nat) (hk : k < 16) :
    laneN (aVNib h l) k = aSA aPrev bytes (o + 16 + k) := by
  have hlt : ¬ o + 16 + k < 16 := by omega
  rw [← lane8_eq_laneN (aVNib h l) ⟨k, hk⟩, aVNib, lane8_and, lane8_tbl1Hi, lane8_tbl1Lo,
    hh ⟨k, hk⟩, hl ⟨k, hk⟩, aSA]
  simp only [hlt, ↓reduceIte, utf8Byte1A]
  rw [show o + 16 + k - 16 = o + k by omega]

/-- The OR of the four chunk error vectors computed from nibble vectors `h0..h3`, `l0..l3`,
    exactly as `.Lbs_utf8_slow` and `.Lutf8_nobs_do_utf8` associate it. `pv` is the vector
    whose lane 15 holds the carried `A` byte. -/
def slowErrNib (pv h0 h1 h2 h3 l0 l1 l2 l3 v13 : BitVec 128) : BitVec 128 :=
  (errVec pv (aVNib h0 l0) v13 h0 ||| errVec (aVNib h0 l0) (aVNib h1 l1) h0 h1) |||
    (errVec (aVNib h1 l1) (aVNib h2 l2) h1 h2 ||| errVec (aVNib h2 l2) (aVNib h3 l3) h2 h3)

theorem slowErrNib_zero_iff (bytes : Fin 64 → UInt8) (pv h0 h1 h2 h3 l0 l1 l2 l3 v13 : BitVec 128)
    (aPrev : BitVec 8)
    (hnib : NibbleVecs bytes h0 h1 h2 h3 l0 l1 l2 l3)
    (hp : laneN pv 15 = aPrev) :
    slowErrNib pv h0 h1 h2 h3 l0 l1 l2 l3 v13 = 0#128 ↔
      ∀ j, j < 64 → blockErrA v13 aPrev bytes j = 0#8 := by
  have bh0 : ∀ i : Fin 16, lane8 h0 i = bN bytes (0 + i.val) >>> 4 := fun i => by
    simp [bN, show i.val < 64 by omega, hnib.hi0 i]
  have bh1 : ∀ i : Fin 16, lane8 h1 i = bN bytes (16 + i.val) >>> 4 := fun i => by
    simp [bN, show 16 + i.val < 64 by omega, hnib.hi1 i]
  have bh2 : ∀ i : Fin 16, lane8 h2 i = bN bytes (32 + i.val) >>> 4 := fun i => by
    simp [bN, show 32 + i.val < 64 by omega, hnib.hi2 i]
  have bh3 : ∀ i : Fin 16, lane8 h3 i = bN bytes (48 + i.val) >>> 4 := fun i => by
    simp [bN, show 48 + i.val < 64 by omega, hnib.hi3 i]
  have bl0 : ∀ i : Fin 16, lane8 l0 i = bN bytes (0 + i.val) &&& 0x0f#8 := fun i => by
    simp [bN, show i.val < 64 by omega, hnib.lo0 i]
  have bl1 : ∀ i : Fin 16, lane8 l1 i = bN bytes (16 + i.val) &&& 0x0f#8 := fun i => by
    simp [bN, show 16 + i.val < 64 by omega, hnib.lo1 i]
  have bl2 : ∀ i : Fin 16, lane8 l2 i = bN bytes (32 + i.val) &&& 0x0f#8 := fun i => by
    simp [bN, show 32 + i.val < 64 by omega, hnib.lo2 i]
  have bl3 : ∀ i : Fin 16, lane8 l3 i = bN bytes (48 + i.val) &&& 0x0f#8 := fun i => by
    simp [bN, show 48 + i.val < 64 by omega, hnib.lo3 i]
  have A0 := laneN_aVNib bytes aPrev h0 l0 0 bh0 bl0
  have A1 := laneN_aVNib bytes aPrev h1 l1 16 bh1 bl1
  have A2 := laneN_aVNib bytes aPrev h2 l2 32 bh2 bl2
  have A3 := laneN_aVNib bytes aPrev h3 l3 48 bh3 bl3
  have H0 := laneN_hiNib bytes v13 h0 0 bh0
  have H1 := laneN_hiNib bytes v13 h1 16 bh1
  have H2 := laneN_hiNib bytes v13 h2 32 bh2
  have H3 := laneN_hiNib bytes v13 h3 48 bh3
  have E0 : ∀ i : Fin 16, lane8 (errVec pv (aVNib h0 l0) v13 h0) i =
      blockErrA v13 aPrev bytes (0 + i.val) := fun i =>
    errVec_lane (aSA aPrev bytes) (hiS v13 bytes) 0 _ _ _ _ (by rw [hp]; rfl) A0
      (fun k _ hk => by simp [hiS, hk]) H0 i
  have E1 : ∀ i : Fin 16, lane8 (errVec (aVNib h0 l0) (aVNib h1 l1) h0 h1) i =
      blockErrA v13 aPrev bytes (16 + i.val) := fun i =>
    errVec_lane (aSA aPrev bytes) (hiS v13 bytes) 16 _ _ _ _ (A0 15 (by omega)) A1
      (fun k _ hk => H0 k hk) H1 i
  have E2 : ∀ i : Fin 16, lane8 (errVec (aVNib h1 l1) (aVNib h2 l2) h1 h2) i =
      blockErrA v13 aPrev bytes (32 + i.val) := fun i =>
    errVec_lane (aSA aPrev bytes) (hiS v13 bytes) 32 _ _ _ _ (A1 15 (by omega)) A2
      (fun k _ hk => H1 k hk) H2 i
  have E3 : ∀ i : Fin 16, lane8 (errVec (aVNib h2 l2) (aVNib h3 l3) h2 h3) i =
      blockErrA v13 aPrev bytes (48 + i.val) := fun i =>
    errVec_lane (aSA aPrev bytes) (hiS v13 bytes) 48 _ _ _ _ (A2 15 (by omega)) A3
      (fun k _ hk => H2 k hk) H3 i
  unfold slowErrNib
  simp only [BitVec.or_eq_zero_iff, eq_zero_iff_lanes, E0, E1, E2, E3]
  constructor
  · rintro ⟨⟨z0, z1⟩, z2, z3⟩ j hj
    have hd : j / 16 = 0 ∨ j / 16 = 1 ∨ j / 16 = 2 ∨ j / 16 = 3 := by omega
    rcases hd with hd | hd | hd | hd
    · have := z0 ⟨j % 16, by omega⟩
      rwa [show 0 + j % 16 = j by omega] at this
    · have := z1 ⟨j % 16, by omega⟩
      rwa [show 16 + j % 16 = j by omega] at this
    · have := z2 ⟨j % 16, by omega⟩
      rwa [show 32 + j % 16 = j by omega] at this
    · have := z3 ⟨j % 16, by omega⟩
      rwa [show 48 + j % 16 = j by omega] at this
  · intro h
    exact ⟨⟨fun i => h _ (by omega), fun i => h _ (by omega)⟩,
      fun i => h _ (by omega), fun i => h _ (by omega)⟩

/-- Mode 1 ASCII fast-path test (`.Lprocess_bs`, `tst x15, #0x8888888888888888`):
    if zero, every byte in `bytes` is ASCII (`≤ 0x7f`) and `x24 &&& 0x8888... = 0`. -/
theorem fast_cond_bs (bytes : Fin 64 → UInt8) (h0 h1 h2 h3 l0 l1 l2 l3 : BitVec 128)
    (x24 : BitVec 64)
    (hnib : NibbleVecs bytes h0 h1 h2 h3 l0 l1 l2 l3)
    (hz : (lane64 ((h0 ||| h1) ||| (h2 ||| h3)) 0 |||
        lane64 ((h0 ||| h1) ||| (h2 ||| h3)) 1 ||| x24) &&&
          0x8888888888888888#64 = 0#64) :
    (∀ j, bytes j ≤ 0x7f) ∧ x24 &&& 0x8888888888888888#64 = 0#64 := by
  have conv : ∀ (b : UInt8), (b.toBitVec >>> 4) &&& 0x08#8 = 0#8 → b ≤ 0x7f := by
    intro b hb
    bv_decide
  have hsplit : ∀ A B C D : BitVec 128,
      (lane64 ((A ||| B) ||| (C ||| D)) 0 ||| lane64 ((A ||| B) ||| (C ||| D)) 1 ||| x24) &&&
          0x8888888888888888#64 = 0#64 →
      A &&& splat8 0x08#8 = 0#128 ∧ B &&& splat8 0x08#8 = 0#128 ∧
      C &&& splat8 0x08#8 = 0#128 ∧ D &&& splat8 0x08#8 = 0#128 ∧
      x24 &&& 0x8888888888888888#64 = 0#64 := by
    intro A B C D hz
    simp only [lane64, splat8, Fin.val_zero, Fin.val_one, Nat.reduceMul] at hz ⊢
    bv_decide
  obtain ⟨hA, hB, hC, hD, hx⟩ := hsplit _ _ _ _ hz
  refine ⟨fun j => ?_, hx⟩
  obtain ⟨j, hj⟩ := j
  have hd : j / 16 = 0 ∨ j / 16 = 1 ∨ j / 16 = 2 ∨ j / 16 = 3 := by omega
  rcases hd with hd | hd | hd | hd
  · have := (eq_zero_iff_lanes _).mp hA ⟨j % 16, by omega⟩
    rw [lane8_and, lane8_splat8, hnib.hi0] at this
    have heq : (⟨j % 16, by omega⟩ : Fin 64) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at this
    exact conv _ this
  · have := (eq_zero_iff_lanes _).mp hB ⟨j % 16, by omega⟩
    rw [lane8_and, lane8_splat8, hnib.hi1] at this
    have heq : (⟨16 + j % 16, by omega⟩ : Fin 64) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at this
    exact conv _ this
  · have := (eq_zero_iff_lanes _).mp hC ⟨j % 16, by omega⟩
    rw [lane8_and, lane8_splat8, hnib.hi2] at this
    have heq : (⟨32 + j % 16, by omega⟩ : Fin 64) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at this
    exact conv _ this
  · have := (eq_zero_iff_lanes _).mp hD ⟨j % 16, by omega⟩
    rw [lane8_and, lane8_splat8, hnib.hi3] at this
    have heq : (⟨48 + j % 16, by omega⟩ : Fin 64) = ⟨j, hj⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at this
    exact conv _ this

/-- Converse of `fast_cond_bs`: if the Mode 1 fast-path test is nonzero (slow path taken), then
    the block has a non-ASCII byte or the carry `x24` has a bit in `0x8888888888888888`. -/
theorem slow_cond_bs (bytes : Fin 64 → UInt8) (h0 h1 h2 h3 l0 l1 l2 l3 : BitVec 128)
    (x24 : BitVec 64)
    (hnib : NibbleVecs bytes h0 h1 h2 h3 l0 l1 l2 l3)
    (hnz : (lane64 ((h0 ||| h1) ||| (h2 ||| h3)) 0 |||
        lane64 ((h0 ||| h1) ||| (h2 ||| h3)) 1 ||| x24) &&&
          0x8888888888888888#64 ≠ 0#64) :
    hasNonAscii bytes = true ∨ x24 &&& 0x8888888888888888#64 ≠ 0#64 := by
  cases hna : hasNonAscii bytes
  case true => exact Or.inl rfl
  refine Or.inr fun hx => ?_
  have hascii := (hasNonAscii_eq_false_iff bytes).mp hna
  have conv : ∀ b : UInt8, b ≤ 0x7f → (b.toBitVec >>> 4) &&& 0x88#8 = 0#8 := by
    intro b hb
    bv_decide
  have hA : h0 &&& splat8 0x88#8 = 0#128 := (eq_zero_iff_lanes _).mpr fun i => by
    rw [lane8_and, lane8_splat8, hnib.hi0]; exact conv _ (hascii _)
  have hB : h1 &&& splat8 0x88#8 = 0#128 := (eq_zero_iff_lanes _).mpr fun i => by
    rw [lane8_and, lane8_splat8, hnib.hi1]; exact conv _ (hascii _)
  have hC : h2 &&& splat8 0x88#8 = 0#128 := (eq_zero_iff_lanes _).mpr fun i => by
    rw [lane8_and, lane8_splat8, hnib.hi2]; exact conv _ (hascii _)
  have hD : h3 &&& splat8 0x88#8 = 0#128 := (eq_zero_iff_lanes _).mpr fun i => by
    rw [lane8_and, lane8_splat8, hnib.hi3]; exact conv _ (hascii _)
  have hcomb : ∀ A B C D : BitVec 128, A &&& splat8 0x88#8 = 0#128 →
      B &&& splat8 0x88#8 = 0#128 → C &&& splat8 0x88#8 = 0#128 →
      D &&& splat8 0x88#8 = 0#128 → x24 &&& 0x8888888888888888#64 = 0#64 →
      (lane64 ((A ||| B) ||| (C ||| D)) 0 ||| lane64 ((A ||| B) ||| (C ||| D)) 1 ||| x24) &&&
          0x8888888888888888#64 = 0#64 := by
    intro A B C D hA hB hC hD hx
    simp only [lane64, splat8, Fin.val_zero, Fin.val_one, Nat.reduceMul] at hA hB hC hD ⊢
    bv_decide
  exact hnz (hcomb _ _ _ _ hA hB hC hD hx)

/-- Mode 2 backslash test (`tst x15, #0x4040404040404040` on `ClsVecsNobs`):
    zero iff `hasBackslash bytes = false`. -/
theorem backslash_test_iff (bytes : Fin 64 → UInt8) (c0 c1 c2 c3 : BitVec 128)
    (hcls : ClsVecsNobs bytes c0 c1 c2 c3) :
    ((lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 0 |||
      lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 1) &&& 0x4040404040404040#64 = 0#64) ↔
    hasBackslash bytes = false := by
  have hsplit : ∀ A B C D : BitVec 128,
      ((lane64 ((A ||| B) ||| (C ||| D)) 0 ||| lane64 ((A ||| B) ||| (C ||| D)) 1) &&&
          0x4040404040404040#64 = 0#64) ↔
      (A &&& splat8 0x40#8 = 0#128 ∧ B &&& splat8 0x40#8 = 0#128 ∧
       C &&& splat8 0x40#8 = 0#128 ∧ D &&& splat8 0x40#8 = 0#128) := by
    intro A B C D
    simp only [lane64, splat8, Fin.val_zero, Fin.val_one, Nat.reduceMul]
    bv_decide
  have hbyte : ∀ b : UInt8, (dualNibbleClsNobs b.toBitVec &&& 0x40#8 = 0#8) ↔ b ≠ 0x5c := by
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
  rw [hsplit, hasBackslash_eq_false_iff]
  simp only [eq_zero_iff_lanes, lane8_and, lane8_splat8, hcls.c0, hcls.c1, hcls.c2, hcls.c3, hbyte]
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

/-- Mode 2 non-ASCII test (`tst x15, #0x8080808080808080` on `ClsVecsNobs`):
    zero iff `hasNonAscii bytes = false` (cf. `Stage1AAsm.nonAscii_test_iff`). -/
theorem nonAscii_test_iff (bytes : Fin 64 → UInt8) (c0 c1 c2 c3 : BitVec 128)
    (hcls : ClsVecsNobs bytes c0 c1 c2 c3) :
    ((lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 0 |||
      lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 1) &&& 0x8080808080808080#64 = 0#64) ↔
    hasNonAscii bytes = false := by
  have hsplit : ∀ A B C D : BitVec 128,
      ((lane64 ((A ||| B) ||| (C ||| D)) 0 ||| lane64 ((A ||| B) ||| (C ||| D)) 1) &&&
          0x8080808080808080#64 = 0#64) ↔
      (A &&& splat8 0x80#8 = 0#128 ∧ B &&& splat8 0x80#8 = 0#128 ∧
       C &&& splat8 0x80#8 = 0#128 ∧ D &&& splat8 0x80#8 = 0#128) := by
    intro A B C D
    simp only [lane64, splat8, Fin.val_zero, Fin.val_one, Nat.reduceMul]
    bv_decide
  have hbyte : ∀ b : UInt8, (dualNibbleClsNobs b.toBitVec &&& 0x80#8 = 0#8) ↔ b ≤ 0x7f := by
    have h : ∀ x : BitVec 8, (dualNibbleClsNobs x &&& 0x80#8 = 0#8) ↔ x.toNat ≤ 127 := by
      decide
    intro b
    rw [UInt8.le_iff_toNat_le]
    exact h b.toBitVec
  rw [hsplit, hasNonAscii_eq_false_iff]
  simp only [eq_zero_iff_lanes, lane8_and, lane8_splat8, hcls.c0, hcls.c1, hcls.c2, hcls.c3, hbyte]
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

/-! ## Part 2: NEON symbolic-execution wrappers -/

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

theorem n_cmeq16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true true 0#2 rm 0b10001#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (cmeq16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_cmeq16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_cmhi16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true true 0#2 rm 0b00110#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (cmhi16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_cmhi16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

theorem n_add16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdThreeSame true false 0#2 rm 0b10000#5 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (add16 a b)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_add16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc]
  rfl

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

theorem n_ext16
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rm rn rd : BitVec 5} {imm4 : BitVec 4} {a b : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdExt true rm imm4 rn rd))
    (hn : s.readVReg128 rn = a) (hm : s.readVReg128 rm = b) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (ext16 a b imm4)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  subst hn hm hk
  refine step_ext16 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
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

theorem n_insB15
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128} {x : BitVec 64}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup true false 0b11111#5 0b0011#4 rn rd))
    (hr : (rn == 31#5) = false) (hd : s.readVReg128 rd = a) (hx : s.readReg64 (.gpr rn) = x) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (setLane8_15 a (x.truncate 8))).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rn = .gpr rn := by simp [Reg.fromZRBits, hr]
  subst hd hx hk
  refine step_insB15 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

theorem n_dup4s
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {x : BitVec 64}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup true false 0b00100#5 0b0001#4 rn rd))
    (hr : (rn == 31#5) = false) (hx : s.readReg64 (.gpr rn) = x) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeVReg128 rd (splat32 (x.truncate 32))).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rn = .gpr rn := by simp [Reg.fromZRBits, hr]
  subst hx hk
  refine step_dup4s (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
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

theorem n_fmovWS
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.fmovGprVec false 0#2 0#2 6#3 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) ((lane32 a 0).zeroExtend 64)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_fmovWS (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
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

theorem n_umovB15
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup false false 0b11111#5 0b0111#4 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) ((lane8 a 15).zeroExtend 64)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_umovB15 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

theorem n_umovS3
    {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {base k k' : BitVec 64} {rn rd : BitVec 5} {a : BitVec 128}
    (hrun : s.status = .Running)
    (hfetch : prog.fetch (base + k) = some (.simdInsDup false false 0b11100#5 0b0111#4 rn rd))
    (hr : (rd == 31#5) = false) (hn : s.readVReg128 rn = a) (hk : k + 4#64 = k')
    (hnext : SepWP prog target_pc ((s.writeReg64 (.gpr rd) ((lane32 a 3).zeroExtend 64)).setPC (base + k')) P post oom) :
    SepWP prog target_pc (s.setPC (base + k)) P post oom := by
  have hreg : Reg.fromZRBits rd = .gpr rd := by simp [Reg.fromZRBits, hr]
  subst hn hk
  refine step_umovS3 (s := s.setPC (base + k)) (pc := base + k) rfl hrun hfetch ?_ hnext
  rw [BitVec.add_assoc, hreg]
  rfl

syntax "nstep2 " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstep2 $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption)
        (by wp_norm_lhs) (by wp_norm_lhs) (by decide) ?_)

syntax "nstep1 " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstep1 $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption)
        (by wp_norm_lhs) (by decide) ?_)

syntax "nstep0 " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstep0 $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption)
        (by decide) ?_)

syntax "nstepR " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstepR $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption) rfl
        (by wp_norm_lhs) (by decide) ?_)

syntax "nstepI " term:max term:max term:max : tactic
macro_rules
  | `(tactic| nstepI $r ($_ + $k) ($_ + $n)) =>
    `(tactic| refine $r (k := $k) (k' := $n) (by wp_norm_lhs) (by with_reducible assumption) rfl
        (by wp_norm_lhs) (by wp_norm_lhs) (by decide) ?_)

/-! ## Part 3: Register frames and incomplete-marker algebra -/

/-- Live GPRs preserved by Mode 1 UTF-8 (`.Lprocess_bs` / `.Lbs_utf8_slow`): everything except
    scratch `x9..x15`, carry `x24`, and the clean-block counter `x19` (set to `-1` by
    `.Lbs_utf8_slow`). -/
def bsUtf8KeptGprs : List Reg :=
  [.x0, .x1, .x2, .x16, .x18, .x20, .x21, .x22, .x23, .x25, .x26, .x27, .x28, .x29, .x30]

/-- Live GPRs preserved on every path of Mode 2 `.Lutf8_nobs_do_utf8` (including
    `.Lutf8_switch_to_bs`, which retargets `x26` and resets `x19`). -/
def utf8NobsKeptGprs : List Reg :=
  [.x0, .x1, .x2, .x16, .x18, .x20, .x21, .x22, .x23, .x25, .x27, .x28, .x29, .x30]

/-- Live GPRs preserved by `.Lprocess_utf8_nobs` (includes `x24`). -/
def allLiveGprs : List Reg :=
  [.x0, .x1, .x2, .x16, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30]

/-- Live GPRs preserved by `.Lenter_utf8_nobs` (writes `x26` and scratch `x9`, keeps `x24`). -/
def enterUtf8KeptGprs : List Reg :=
  [.x0, .x1, .x2, .x16, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27, .x28, .x29, .x30]

/-- SIMD registers preserved by Mode 1 UTF-8 (`.Lprocess_bs` → `.Lbs_after_nibbles`,
    when `v11 = splat32 64`). -/
def bsUtf8KeptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 14#5, 15#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- SIMD registers preserved by `.Lprocess_utf8_nobs` (writes only `v0..v7`). -/
def nibblesKeptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- SIMD registers preserved by `.Lenter_utf8_nobs` (writes only `v30`; keeps `v0..v7` nibbles). -/
def enterUtf8KeptVregs : List (BitVec 5) :=
  [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5,
   8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5,
   24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 31#5]

/-- SIMD registers preserved on the Mode 2 no-backslash fall-through (`0x608 → 0x744`). -/
def utf8NobsKeptVregs : List (BitVec 5) :=
  [8#5, 9#5, 10#5, 11#5, 14#5, 15#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 31#5]

/-- All SIMD registers `v0..v31`. -/
def allVregsU : List (BitVec 5) :=
  [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5,
   16#5, 17#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5]

/-- Frame of Mode 1 UTF-8 (`.Lprocess_bs → .Lbs_after_nibbles`). -/
def BsUtf8Frame (s sf : State) : Prop :=
  sf.sp = s.sp ∧ GprsEq bsUtf8KeptGprs s sf ∧ VregsEq bsUtf8KeptVregs s sf

private theorem commonConstGprs_sub_bs : ∀ r ∈ commonConstGprs, r ∈ bsUtf8KeptGprs := by
  intro r hr
  simp only [commonConstGprs, bsUtf8KeptGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem commonConstGprs_sub_all : ∀ r ∈ commonConstGprs, r ∈ allLiveGprs := by
  intro r hr
  simp only [commonConstGprs, allLiveGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem commonConstGprs_sub_enter : ∀ r ∈ commonConstGprs, r ∈ enterUtf8KeptGprs := by
  intro r hr
  simp only [commonConstGprs, enterUtf8KeptGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem bsUtf8KeptGprs_sub_all : ∀ r ∈ bsUtf8KeptGprs, r ∈ allLiveGprs := by
  intro r hr
  simp only [bsUtf8KeptGprs, allLiveGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem utf8NobsKeptGprs_sub_bs : ∀ r ∈ utf8NobsKeptGprs, r ∈ bsUtf8KeptGprs := by
  intro r hr
  simp only [utf8NobsKeptGprs, bsUtf8KeptGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem commonConstGprs_sub_nobs : ∀ r ∈ commonConstGprs, r ∈ utf8NobsKeptGprs := by
  intro r hr
  simp only [commonConstGprs, utf8NobsKeptGprs, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The incomplete-at-end test on the last three high nibbles of a chunk
    (`cmp w10, #12; ccmp w11, #14, #2, lo; ccmp w12, #15, #2, lo`). -/
def incH (h3 : BitVec 128) : Bool :=
  decide (laneN h3 15 ≥ 12#8) || decide (laneN h3 14 ≥ 14#8) || decide (laneN h3 13 ≥ 15#8)

theorem laneN_13 (v : BitVec 128) : laneN v 13 = (v >>> 104).truncate 8 := rfl
theorem laneN_14 (v : BitVec 128) : laneN v 14 = (v >>> 112).truncate 8 := rfl
theorem laneN_15 (v : BitVec 128) : laneN v 15 = (v >>> 120).truncate 8 := rfl
theorem lane32_3 (v : BitVec 128) : lane32 v 3 = (v >>> 96).truncate 32 := rfl
theorem condCC_true : ConditionHolds CondCode.CC { c := true } = false := rfl
theorem condCS_true : ConditionHolds CondCode.CS { c := true } = true := rfl

/-- `x24` after `orr x13, x13, #0x8000; csel x24, x13, xzr, hs`, as presented by the symbolic
    executor. -/
def x24Out8000 (h3 : BitVec 128) (a15 : BitVec 8) : BitVec 64 :=
  if (if (if (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane32 h3 3) >>> 24)).ult 12#32 = true
          then (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane32 h3 3) >>> 16 &&& 255#64)).ult 14#32
          else ConditionHolds CondCode.CC { c := true }) = true
        then (15#32).ule (BitVec.truncate 32 (BitVec.zeroExtend 64 (lane32 h3 3) >>> 8 &&& 255#64))
        else ConditionHolds CondCode.CS { c := true }) = true
    then BitVec.zeroExtend 64 a15 ||| 0x8000#64
    else 0#64

theorem x24_out_8000 (h3 : BitVec 128) (a15 : BitVec 8) :
    x24Out8000 h3 a15 = if incH h3 then 0x8000#64 ||| a15.zeroExtend 64 else 0#64 := by
  simp only [x24Out8000, incH, laneN_13, laneN_14, laneN_15, lane32_3, condCC_true, condCS_true]
  bv_decide

theorem incH_eq_materialize (v13 v30 : BitVec 128) :
    (if incH v13 then 0x8000#64 ||| (lane8 v30 15).zeroExtend 64 else 0#64) =
      materializeIncomplete v13 v30 := by
  unfold incH materializeIncomplete
  change (if (decide (laneN v13 15 ≥ 12#8) || decide (laneN v13 14 ≥ 14#8) ||
        decide (laneN v13 13 ≥ 15#8)) = true
      then 0x8000#64 ||| (laneN v30 15).zeroExtend 64 else 0#64) = _
  simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]

/-! ## Part 4: Mode 1 UTF-8 (`.Lprocess_bs` → `.Lbs_after_nibbles`) -/

private theorem bs_nibbles_test_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.process_bs) (hrun : s.status = .Running) :
    let h0 := ushr16_4 (s.readVReg128 0#5)
    let h1 := ushr16_4 (s.readVReg128 1#5)
    let h2 := ushr16_4 (s.readVReg128 2#5)
    let h3 := ushr16_4 (s.readVReg128 3#5)
    let tstZero := ((lane64 ((h0 ||| h1) ||| (h2 ||| h3)) 0 |||
        lane64 ((h0 ||| h1) ||| (h2 ||| h3)) 1 ||| s.readReg64 .x24) &&&
          0x8888888888888888#64) == 0#64
    SepWP (stage1WordsProgram base)
      (if tstZero then base + Stage1Labels.bs_after_nibbles else base + Stage1Labels.bs_utf8_slow) s P
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = h0 ∧
          sf.readVReg128 1#5 = h1 ∧
          sf.readVReg128 2#5 = h2 ∧
          sf.readVReg128 3#5 = h3 ∧
          sf.readVReg128 4#5 = s.readVReg128 0#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 5#5 = s.readVReg128 1#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 6#5 = s.readVReg128 2#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 7#5 = s.readVReg128 3#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 12#5 = s.readVReg128 12#5 ∧
          sf.readVReg128 13#5 = s.readVReg128 13#5 ∧
          sf.readReg64 .x24 = s.readReg64 .x24 ∧
          sf.readReg64 .x19 = s.readReg64 .x19 ∧
          BsUtf8Frame s sf) P) := by
  dsimp only
  change s.pc = base + 0xbe8#64 at hpc
  have := stage1_fetch base stage1_decode_0xbe8
  have := stage1_fetch base stage1_decode_0xbec
  have := stage1_fetch base stage1_decode_0xbf0
  have := stage1_fetch base stage1_decode_0xbf4
  have := stage1_fetch base stage1_decode_0xbf8
  have := stage1_fetch base stage1_decode_0xbfc
  have := stage1_fetch base stage1_decode_0xc00
  have := stage1_fetch base stage1_decode_0xc04
  have := stage1_fetch base stage1_decode_0xc08
  have := stage1_fetch base stage1_decode_0xc0c
  have := stage1_fetch base stage1_decode_0xc10
  have := stage1_fetch base stage1_decode_0xc14
  have := stage1_fetch base stage1_decode_0xc18
  have := stage1_fetch base stage1_decode_0xc1c
  have := stage1_fetch base stage1_decode_0xc20
  have := stage1_fetch base stage1_decode_0xc24
  have := stage1_fetch base stage1_decode_0xc28
  generalize stage1WordsProgram base = prog at *
  simp only [BsUtf8Frame, GprsEq, VregsEq, bsUtf8KeptGprs, bsUtf8KeptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_and16 (base + 0xbe8#64) (base + 0xbec#64)
  nstep2 n_and16 (base + 0xbec#64) (base + 0xbf0#64)
  nstep2 n_and16 (base + 0xbf0#64) (base + 0xbf4#64)
  nstep2 n_and16 (base + 0xbf4#64) (base + 0xbf8#64)
  nstep1 n_ushr16_4 (base + 0xbf8#64) (base + 0xbfc#64)
  nstep1 n_ushr16_4 (base + 0xbfc#64) (base + 0xc00#64)
  nstep1 n_ushr16_4 (base + 0xc00#64) (base + 0xc04#64)
  nstep1 n_ushr16_4 (base + 0xc04#64) (base + 0xc08#64)
  nstep2 n_orr16 (base + 0xc08#64) (base + 0xc0c#64)
  nstep2 n_orr16 (base + 0xc0c#64) (base + 0xc10#64)
  nstep2 n_orr16 (base + 0xc10#64) (base + 0xc14#64)
  nstepR n_fmovXD (base + 0xc14#64) (base + 0xc18#64)
  nstepR n_umovD1 (base + 0xc18#64) (base + 0xc1c#64)
  wp_step
  wp_step
  wp_step
  wp_step
  by_cases hz : ((lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 0 |||
      lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 1 |||
      s.readReg64 .x24) &&& 0x8888888888888888#64) = 0#64
  · have hbeq : (((lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 0 |||
      lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 1 |||
      s.readReg64 .x24) &&& 0x8888888888888888#64) == 0#64) = true := beq_iff_eq.mpr hz
    simp only [hbeq, ↓reduceIte, not_true_eq_false]
    wp_done
  · have hbeq : (((lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 0 |||
      lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 1 |||
      s.readReg64 .x24) &&& 0x8888888888888888#64) == 0#64) = false := beq_false_of_ne hz
    simp only [hbeq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    wp_done

private theorem bs_utf8_slow_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.bs_utf8_slow) (hrun : s.status = .Running)
    (hv8 : s.readVReg128 8#5 = utf8Tbl1HiVec) (hv9 : s.readVReg128 9#5 = utf8Tbl1LoVec)
    (hv10 : s.readVReg128 10#5 = utf8Tbl2HiVec) (hv11 : s.readVReg128 11#5 = splat32 64#32)
    (hv25 : s.readVReg128 25#5 = splat8 0x0f#8) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_after_nibbles) s P
      (sepPost (fun sf =>
          (∃ pv, laneN pv 15 = prevA (s.readReg64 .x24) ∧
            sf.readVReg128 12#5 = s.readVReg128 12#5 |||
              slowErrNib pv (s.readVReg128 0#5) (s.readVReg128 1#5) (s.readVReg128 2#5)
                (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5) (s.readVReg128 6#5)
                (s.readVReg128 7#5) (s.readVReg128 13#5)) ∧
          sf.readVReg128 13#5 = s.readVReg128 3#5 ∧
          sf.readReg64 .x24 =
            (if incH (s.readVReg128 3#5)
              then 0x8000#64 ||| (lane8 (aVNib (s.readVReg128 3#5) (s.readVReg128 7#5)) 15).zeroExtend 64
              else 0#64) ∧
          sf.readVReg128 0#5 = s.readVReg128 0#5 ∧
          sf.readVReg128 1#5 = s.readVReg128 1#5 ∧
          sf.readVReg128 2#5 = s.readVReg128 2#5 ∧
          sf.readVReg128 3#5 = s.readVReg128 3#5 ∧
          sf.readVReg128 4#5 = s.readVReg128 4#5 ∧
          sf.readVReg128 5#5 = s.readVReg128 5#5 ∧
          sf.readVReg128 6#5 = s.readVReg128 6#5 ∧
          sf.readVReg128 7#5 = s.readVReg128 7#5 ∧
          sf.readReg64 .x19 = -1#64 ∧
          BsUtf8Frame s sf) P) := by
  change s.pc = base + 0x1024#64 at hpc
  show SepWP _ (base + 0xc2c#64) _ _ _
  have := stage1_fetch base stage1_decode_0x1024
  have := stage1_fetch base stage1_decode_0x1028
  have := stage1_fetch base stage1_decode_0x102c
  have := stage1_fetch base stage1_decode_0x1030
  have := stage1_fetch base stage1_decode_0x1034
  have := stage1_fetch base stage1_decode_0x1038
  have := stage1_fetch base stage1_decode_0x103c
  have := stage1_fetch base stage1_decode_0x1040
  have := stage1_fetch base stage1_decode_0x1044
  have := stage1_fetch base stage1_decode_0x1048
  have := stage1_fetch base stage1_decode_0x104c
  have := stage1_fetch base stage1_decode_0x1050
  have := stage1_fetch base stage1_decode_0x1054
  have := stage1_fetch base stage1_decode_0x1058
  have := stage1_fetch base stage1_decode_0x105c
  have := stage1_fetch base stage1_decode_0x1060
  have := stage1_fetch base stage1_decode_0x1064
  have := stage1_fetch base stage1_decode_0x1068
  have := stage1_fetch base stage1_decode_0x106c
  have := stage1_fetch base stage1_decode_0x1070
  have := stage1_fetch base stage1_decode_0x1074
  have := stage1_fetch base stage1_decode_0x1078
  have := stage1_fetch base stage1_decode_0x107c
  have := stage1_fetch base stage1_decode_0x1080
  have := stage1_fetch base stage1_decode_0x1084
  have := stage1_fetch base stage1_decode_0x1088
  have := stage1_fetch base stage1_decode_0x108c
  have := stage1_fetch base stage1_decode_0x1090
  have := stage1_fetch base stage1_decode_0x1094
  have := stage1_fetch base stage1_decode_0x1098
  have := stage1_fetch base stage1_decode_0x109c
  have := stage1_fetch base stage1_decode_0x10a0
  have := stage1_fetch base stage1_decode_0x10a4
  have := stage1_fetch base stage1_decode_0x10a8
  have := stage1_fetch base stage1_decode_0x10ac
  have := stage1_fetch base stage1_decode_0x10b0
  have := stage1_fetch base stage1_decode_0x10b4
  have := stage1_fetch base stage1_decode_0x10b8
  have := stage1_fetch base stage1_decode_0x10bc
  have := stage1_fetch base stage1_decode_0x10c0
  have := stage1_fetch base stage1_decode_0x10c4
  have := stage1_fetch base stage1_decode_0x10c8
  have := stage1_fetch base stage1_decode_0x10cc
  have := stage1_fetch base stage1_decode_0x10d0
  have := stage1_fetch base stage1_decode_0x10d4
  have := stage1_fetch base stage1_decode_0x10d8
  have := stage1_fetch base stage1_decode_0x10dc
  have := stage1_fetch base stage1_decode_0x10e0
  have := stage1_fetch base stage1_decode_0x10e4
  have := stage1_fetch base stage1_decode_0x10e8
  have := stage1_fetch base stage1_decode_0x10ec
  have := stage1_fetch base stage1_decode_0x10f0
  have := stage1_fetch base stage1_decode_0x10f4
  have := stage1_fetch base stage1_decode_0x10f8
  have := stage1_fetch base stage1_decode_0x10fc
  have := stage1_fetch base stage1_decode_0x1100
  have := stage1_fetch base stage1_decode_0x1104
  have := stage1_fetch base stage1_decode_0x1108
  have := stage1_fetch base stage1_decode_0x110c
  have := stage1_fetch base stage1_decode_0x1110
  have := stage1_fetch base stage1_decode_0x1114
  have := stage1_fetch base stage1_decode_0x1118
  have := stage1_fetch base stage1_decode_0x111c
  have := stage1_fetch base stage1_decode_0x1120
  have := stage1_fetch base stage1_decode_0x1124
  have := stage1_fetch base stage1_decode_0x1128
  have := stage1_fetch base stage1_decode_0x112c
  have := stage1_fetch base stage1_decode_0x1130
  have := stage1_fetch base stage1_decode_0x1134
  have := stage1_fetch base stage1_decode_0x1138
  have := stage1_fetch base stage1_decode_0x113c
  generalize stage1WordsProgram base = prog at *
  simp only [BsUtf8Frame, GprsEq, VregsEq, bsUtf8KeptGprs, bsUtf8KeptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  wp_step
  nstep0 n_movi16b (base + 0x1028#64) (base + 0x102c#64)
  nstep2 n_tbl16 (base + 0x102c#64) (base + 0x1030#64)
  nstep2 n_tbl16 (base + 0x1030#64) (base + 0x1034#64)
  nstep2 n_tbl16 (base + 0x1034#64) (base + 0x1038#64)
  nstep2 n_tbl16 (base + 0x1038#64) (base + 0x103c#64)
  nstep2 n_tbl16 (base + 0x103c#64) (base + 0x1040#64)
  nstep2 n_tbl16 (base + 0x1040#64) (base + 0x1044#64)
  nstep2 n_tbl16 (base + 0x1044#64) (base + 0x1048#64)
  nstep2 n_tbl16 (base + 0x1048#64) (base + 0x104c#64)
  nstep2 n_and16 (base + 0x104c#64) (base + 0x1050#64)
  nstep2 n_and16 (base + 0x1050#64) (base + 0x1054#64)
  nstep2 n_and16 (base + 0x1054#64) (base + 0x1058#64)
  nstep2 n_and16 (base + 0x1058#64) (base + 0x105c#64)
  wp_step
  wp_step
  wp_step
  nstepI n_insB15 (base + 0x1068#64) (base + 0x106c#64)
  nstep2 n_ext16 (base + 0x106c#64) (base + 0x1070#64)
  nstep2 n_ext16 (base + 0x1070#64) (base + 0x1074#64)
  nstep2 n_ext16 (base + 0x1074#64) (base + 0x1078#64)
  nstep2 n_ext16 (base + 0x1078#64) (base + 0x107c#64)
  nstepR n_umovB15 (base + 0x107c#64) (base + 0x1080#64)
  nstep2 n_tbl16 (base + 0x1080#64) (base + 0x1084#64)
  nstep2 n_tbl16 (base + 0x1084#64) (base + 0x1088#64)
  nstep2 n_tbl16 (base + 0x1088#64) (base + 0x108c#64)
  nstep2 n_tbl16 (base + 0x108c#64) (base + 0x1090#64)
  nstep2 n_and16 (base + 0x1090#64) (base + 0x1094#64)
  nstep2 n_and16 (base + 0x1094#64) (base + 0x1098#64)
  nstep2 n_and16 (base + 0x1098#64) (base + 0x109c#64)
  nstep2 n_and16 (base + 0x109c#64) (base + 0x10a0#64)
  nstep2 n_ext16 (base + 0x10a0#64) (base + 0x10a4#64)
  nstep2 n_ext16 (base + 0x10a4#64) (base + 0x10a8#64)
  nstep2 n_ext16 (base + 0x10a8#64) (base + 0x10ac#64)
  nstep2 n_ext16 (base + 0x10ac#64) (base + 0x10b0#64)
  nstep2 n_cmhi16 (base + 0x10b0#64) (base + 0x10b4#64)
  nstep2 n_cmeq16 (base + 0x10b4#64) (base + 0x10b8#64)
  nstep2 n_cmhi16 (base + 0x10b8#64) (base + 0x10bc#64)
  nstep2 n_cmeq16 (base + 0x10bc#64) (base + 0x10c0#64)
  nstep2 n_orr16 (base + 0x10c0#64) (base + 0x10c4#64)
  nstep2 n_orr16 (base + 0x10c4#64) (base + 0x10c8#64)
  nstep2 n_add16 (base + 0x10c8#64) (base + 0x10cc#64)
  nstep2 n_add16 (base + 0x10cc#64) (base + 0x10d0#64)
  nstep2 n_ext16 (base + 0x10d0#64) (base + 0x10d4#64)
  nstep2 n_ext16 (base + 0x10d4#64) (base + 0x10d8#64)
  nstep2 n_ext16 (base + 0x10d8#64) (base + 0x10dc#64)
  nstep2 n_ext16 (base + 0x10dc#64) (base + 0x10e0#64)
  nstep2 n_cmhi16 (base + 0x10e0#64) (base + 0x10e4#64)
  nstep2 n_cmeq16 (base + 0x10e4#64) (base + 0x10e8#64)
  nstep2 n_cmhi16 (base + 0x10e8#64) (base + 0x10ec#64)
  nstep2 n_cmeq16 (base + 0x10ec#64) (base + 0x10f0#64)
  nstep2 n_orr16 (base + 0x10f0#64) (base + 0x10f4#64)
  nstep2 n_orr16 (base + 0x10f4#64) (base + 0x10f8#64)
  nstep2 n_add16 (base + 0x10f8#64) (base + 0x10fc#64)
  nstep2 n_add16 (base + 0x10fc#64) (base + 0x1100#64)
  nstep2 n_orr16 (base + 0x1100#64) (base + 0x1104#64)
  nstep2 n_orr16 (base + 0x1104#64) (base + 0x1108#64)
  nstep2 n_orr16 (base + 0x1108#64) (base + 0x110c#64)
  nstep2 n_orr16 (base + 0x110c#64) (base + 0x1110#64)
  nstepR n_umovS3 (base + 0x1110#64) (base + 0x1114#64)
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  nstep1 n_mov16 (base + 0x1134#64) (base + 0x1138#64)
  nstep0 n_movi4s (base + 0x1138#64) (base + 0x113c#64)
  wp_step
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?v12, ?v13, ?x24, ?rest⟩, Entails.refl _⟩
  case rest =>
    and_intros <;>
      first
        | wp_norm_lhs
        | exact Eq.trans (by wp_norm_lhs) (Eq.symm (by assumption))
  case v12 =>
    refine Exists.intro ?pv (And.intro ?hp ?he)
    case he =>
      refine Eq.trans (by wp_norm_lhs) ?_
      rfl
    case hp =>
      show lane8 _ (15 : Fin 16) = _
      rw [lane8_setLane8_15]
      simp only [show ((15 : Fin 16) : Nat) = 15 from rfl, ↓reduceIte]
      generalize s.readReg64 (Reg.gpr 24#5) = x
      simp only [prevA]
      by_cases h : x = 0#64 <;> simp [h]
  case v13 =>
    wp_norm_lhs
  case x24 =>
    refine Eq.trans (by wp_norm_lhs) ?_
    exact x24_out_8000 (s.readVReg128 3#5) (lane8 (aVNib (s.readVReg128 3#5) (s.readVReg128 7#5)) 15)

/-- **Theorem 1 (Mode 1 UTF-8):** `.Lprocess_bs` (`0xbe8`) → `.Lbs_after_nibbles` (`0xc2c`).
    Splits raw bytes in `v0..v3` into `NibbleVecs` (`v0..v3` high nibbles, `v4..v7` low nibbles),
    runs the ASCII fast-path test, and executes `.Lbs_utf8_slow` when needed, advancing `Utf8Inv`
    by `List.ofFn bytes` while preserving `CommonConsts`, `v11 = splat32 64`, `BsUtf8Frame`, and `P`.
    The last conjunct records the clean-block counter: the slow path (taken iff the block has a
    non-ASCII byte or `x24` has a bit in `0x8888...`) sets `x19 := -1`; the fast path keeps
    `x19` and `x24`. -/
theorem bs_utf8_step_spec (base lutBase : BitVec 64) (s : State) (P : SepProp)
    (bs : List UInt8) (bytes : Fin 64 → UInt8)
    (hpc : s.pc = base + Stage1Labels.process_bs) (hrun : s.status = .Running)
    (hraw : RawBlockVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5)
      (s.readVReg128 2#5) (s.readVReg128 3#5))
    (hc : CommonConsts lutBase s)
    (hv11 : s.readVReg128 11#5 = splat32 64#32)
    (hinv : Utf8Inv bs (s.readVReg128 12#5) (s.readVReg128 13#5) (s.readReg64 .x24)) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_after_nibbles) s P
      (sepPost (fun sf =>
          NibbleVecs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5) (sf.readVReg128 2#5)
            (sf.readVReg128 3#5) (sf.readVReg128 4#5) (sf.readVReg128 5#5) (sf.readVReg128 6#5)
            (sf.readVReg128 7#5) ∧
          Utf8Inv (bs ++ List.ofFn bytes) (sf.readVReg128 12#5) (sf.readVReg128 13#5)
            (sf.readReg64 .x24) ∧
          CommonConsts lutBase sf ∧
          sf.readVReg128 11#5 = splat32 64#32 ∧
          BsUtf8Frame s sf ∧
          (if hasNonAscii bytes = true ∨ s.readReg64 .x24 &&& 0x8888888888888888#64 ≠ 0#64 then
              sf.readReg64 .x19 = -1#64 ∧
              (sf.readReg64 .x24 = 0#64 ∨ sf.readReg64 .x24 &&& 0x8000#64 = 0x8000#64)
            else
              sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x24 = s.readReg64 .x24)) P) := by
  have h1 := bs_nibbles_test_exec base s P hpc hrun
  by_cases hz : ((lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 0 |||
      lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 1 |||
      s.readReg64 .x24) &&& 0x8888888888888888#64) = 0#64
  · have hbeq : (((lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 0 |||
      lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 1 |||
      s.readReg64 .x24) &&& 0x8888888888888888#64) == 0#64) = true := beq_iff_eq.mpr hz
    simp only [hbeq, ↓reduceIte] at h1
    refine SepWP.mono h1 ?_
    intro sf Pf _ _ ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, e12, e13, e24, e19, hfr⟩, hent⟩
    have hnib : NibbleVecs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5) (sf.readVReg128 2#5)
        (sf.readVReg128 3#5) (sf.readVReg128 4#5) (sf.readVReg128 5#5) (sf.readVReg128 6#5)
        (sf.readVReg128 7#5) :=
      { hi0 := fun i => by rw [e0, lane8_ushr16_4, hraw.b0 i]
        hi1 := fun i => by rw [e1, lane8_ushr16_4, hraw.b1 i]
        hi2 := fun i => by rw [e2, lane8_ushr16_4, hraw.b2 i]
        hi3 := fun i => by rw [e3, lane8_ushr16_4, hraw.b3 i]
        lo0 := fun i => by rw [e4, lane8_and, hc.v25, lane8_splat8, hraw.b0 i]
        lo1 := fun i => by rw [e5, lane8_and, hc.v25, lane8_splat8, hraw.b1 i]
        lo2 := fun i => by rw [e6, lane8_and, hc.v25, lane8_splat8, hraw.b2 i]
        lo3 := fun i => by rw [e7, lane8_and, hc.v25, lane8_splat8, hraw.b3 i] }
    have hz' : (lane64 ((sf.readVReg128 0#5 ||| sf.readVReg128 1#5) |||
          (sf.readVReg128 2#5 ||| sf.readVReg128 3#5)) 0 |||
        lane64 ((sf.readVReg128 0#5 ||| sf.readVReg128 1#5) |||
          (sf.readVReg128 2#5 ||| sf.readVReg128 3#5)) 1 ||| s.readReg64 .x24) &&&
          0x8888888888888888#64 = 0#64 := by
      rw [e0, e1, e2, e3]; exact hz
    obtain ⟨hascii, hx⟩ := fast_cond_bs bytes _ _ _ _ _ _ _ _ _ hnib hz'
    have hcsf : CommonConsts lutBase sf :=
      hc.of_frame (hfr.2.1.mono commonConstGprs_sub_bs) (hfr.2.2.mono (by decide))
    have hna : hasNonAscii bytes = false := (hasNonAscii_eq_false_iff bytes).mpr hascii
    refine ⟨⟨hnib, ?_, hcsf, (hfr.2.2 11#5 (by decide)).trans hv11, hfr, ?_⟩, hent⟩
    · rw [e12, e13, e24]
      exact utf8Inv_fast bytes hinv hascii hx
    · rw [if_neg (by simp [hna, hx])]
      exact ⟨e19, e24⟩
  · have hbeq : (((lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 0 |||
      lane64 ((ushr16_4 (s.readVReg128 0#5) ||| ushr16_4 (s.readVReg128 1#5)) |||
        (ushr16_4 (s.readVReg128 2#5) ||| ushr16_4 (s.readVReg128 3#5))) 1 |||
      s.readReg64 .x24) &&& 0x8888888888888888#64) == 0#64) = false := beq_false_of_ne hz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1
    refine SepWP.seq h1 ?_
    intro sm Pm hpcm hrunm ⟨⟨m0, m1, m2, m3, m4, m5, m6, m7, m12, m13, m24, _m19, hmfr⟩, hentm⟩
    have hcm : CommonConsts lutBase sm :=
      hc.of_frame (hmfr.2.1.mono commonConstGprs_sub_bs) (hmfr.2.2.mono (by decide))
    have hm11 : sm.readVReg128 11#5 = splat32 64#32 := (hmfr.2.2 11#5 (by decide)).trans hv11
    have hnibM : NibbleVecs bytes (sm.readVReg128 0#5) (sm.readVReg128 1#5) (sm.readVReg128 2#5)
        (sm.readVReg128 3#5) (sm.readVReg128 4#5) (sm.readVReg128 5#5) (sm.readVReg128 6#5)
        (sm.readVReg128 7#5) :=
      { hi0 := fun i => by rw [m0, lane8_ushr16_4, hraw.b0 i]
        hi1 := fun i => by rw [m1, lane8_ushr16_4, hraw.b1 i]
        hi2 := fun i => by rw [m2, lane8_ushr16_4, hraw.b2 i]
        hi3 := fun i => by rw [m3, lane8_ushr16_4, hraw.b3 i]
        lo0 := fun i => by rw [m4, lane8_and, hc.v25, lane8_splat8, hraw.b0 i]
        lo1 := fun i => by rw [m5, lane8_and, hc.v25, lane8_splat8, hraw.b1 i]
        lo2 := fun i => by rw [m6, lane8_and, hc.v25, lane8_splat8, hraw.b2 i]
        lo3 := fun i => by rw [m7, lane8_and, hc.v25, lane8_splat8, hraw.b3 i] }
    refine SepWP.weaken_pre hentm ?_
    refine SepWP.mono (bs_utf8_slow_exec base sm P hpcm hrunm hcm.v8 hcm.v9 hcm.v10 hm11 hcm.v25) ?_
    intro sf Pf _ _ ⟨⟨⟨pv, hpv, e12⟩, e13, e24, f0, f1, f2, f3, f4, f5, f6, f7, f19, hffr⟩, hentf⟩
    have hfr : BsUtf8Frame s sf :=
      ⟨hffr.1.trans hmfr.1, hmfr.2.1.trans hffr.2.1, hmfr.2.2.trans hffr.2.2⟩
    have hcsf : CommonConsts lutBase sf :=
      hc.of_frame (hfr.2.1.mono commonConstGprs_sub_bs) (hfr.2.2.mono (by decide))
    have hnibF : NibbleVecs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5) (sf.readVReg128 2#5)
        (sf.readVReg128 3#5) (sf.readVReg128 4#5) (sf.readVReg128 5#5) (sf.readVReg128 6#5)
        (sf.readVReg128 7#5) := by
      rw [f0, f1, f2, f3, f4, f5, f6, f7]; exact hnibM
    have hz' : (lane64 ((sm.readVReg128 0#5 ||| sm.readVReg128 1#5) |||
          (sm.readVReg128 2#5 ||| sm.readVReg128 3#5)) 0 |||
        lane64 ((sm.readVReg128 0#5 ||| sm.readVReg128 1#5) |||
          (sm.readVReg128 2#5 ||| sm.readVReg128 3#5)) 1 ||| s.readReg64 .x24) &&&
          0x8888888888888888#64 ≠ 0#64 := by
      rw [m0, m1, m2, m3]; exact hz
    have hcond := slow_cond_bs bytes _ _ _ _ _ _ _ _ _ hnibM hz'
    have hlast : (if hasNonAscii bytes = true ∨
          s.readReg64 .x24 &&& 0x8888888888888888#64 ≠ 0#64 then
        sf.readReg64 .x19 = -1#64 ∧
        (sf.readReg64 .x24 = 0#64 ∨ sf.readReg64 .x24 &&& 0x8000#64 = 0x8000#64)
      else
        sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x24 = s.readReg64 .x24) := by
      rw [if_pos hcond]
      refine ⟨f19, ?_⟩
      rw [e24]
      split
      · right
        generalize lane8 (aVNib (sm.readVReg128 3#5) (sm.readVReg128 7#5)) 15 = a
        bv_decide
      · left; rfl
    refine ⟨⟨hnibF, ?_, hcsf, (hfr.2.2 11#5 (by decide)).trans hv11, hfr, hlast⟩, hentf⟩
    have hE := slowErrNib_zero_iff bytes pv _ _ _ _ _ _ _ _ (sm.readVReg128 13#5)
      (prevA (sm.readReg64 .x24)) hnibM hpv
    have bh3 : ∀ i : Fin 16, lane8 (sm.readVReg128 3#5) i = bN bytes (48 + i.val) >>> 4 :=
      fun i => by simp [bN, show 48 + i.val < 64 by omega, hnibM.hi3 i]
    have bl3 : ∀ i : Fin 16, lane8 (sm.readVReg128 7#5) i = bN bytes (48 + i.val) &&& 0x0f#8 :=
      fun i => by simp [bN, show 48 + i.val < 64 by omega, hnibM.lo3 i]
    have H3 := laneN_hiNib bytes (sm.readVReg128 13#5) (sm.readVReg128 3#5) 48 bh3
    have l13 : laneN (sm.readVReg128 3#5) 13 = bN bytes 61 >>> 4 := by
      simpa [hiS] using H3 13 (by omega)
    have l14 : laneN (sm.readVReg128 3#5) 14 = bN bytes 62 >>> 4 := by
      simpa [hiS] using H3 14 (by omega)
    have l15 : laneN (sm.readVReg128 3#5) 15 = bN bytes 63 >>> 4 := by
      simpa [hiS] using H3 15 (by omega)
    have hinc : incH (sm.readVReg128 3#5) =
        utf8Incomplete (bN bytes 61) (bN bytes 62) (bN bytes 63) := by
      simp only [incH, utf8Incomplete, l13, l14, l15]
    have hA : lane8 (aVNib (sm.readVReg128 3#5) (sm.readVReg128 7#5)) 15 =
        utf8Byte1A (bN bytes 63) := by
      have := laneN_aVNib bytes (prevA (sm.readReg64 .x24)) (sm.readVReg128 3#5)
        (sm.readVReg128 7#5) 48 bh3 bl3 15 (by omega)
      rw [lane8_eq_laneN]
      change laneN _ 15 = _
      simpa [aSA] using this
    have hinvM : Utf8Inv bs (sm.readVReg128 12#5) (sm.readVReg128 13#5) (sm.readReg64 .x24) := by
      rw [m12, m13, m24]; exact hinv
    rw [e12, e13, e24, hinc, hA]
    exact utf8Inv_slow bytes _ _ hinvM hE l13 l14 l15

/-! ## Part 5: Mode 0→2 entry (`.Lenter_utf8_nobs` → `.Lutf8_nobs_do_utf8`) -/

private theorem enter_utf8_nobs_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.enter_utf8_nobs) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.utf8_nobs_do_utf8) s P
      (sepPost (fun sf =>
          sf.readReg64 .x26 = (lane32 (s.readVReg128 14#5) 0).signExtend 64 ∧
          laneN (sf.readVReg128 30#5) 15 = prevA (s.readReg64 .x24) ∧
          sf.sp = s.sp ∧
          GprsEq enterUtf8KeptGprs s sf ∧
          VregsEq enterUtf8KeptVregs s sf) P) := by
  change s.pc = base + 0x5bc#64 at hpc
  show SepWP _ (base + 0x608#64) _ _ _
  have := stage1_fetch base stage1_decode_0x5bc
  have := stage1_fetch base stage1_decode_0x5c0
  have := stage1_fetch base stage1_decode_0x5c4
  have := stage1_fetch base stage1_decode_0x5c8
  have := stage1_fetch base stage1_decode_0x5cc
  have := stage1_fetch base stage1_decode_0x5d0
  have := stage1_fetch base stage1_decode_0x5d4
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, enterUtf8KeptGprs, enterUtf8KeptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstepR n_fmovWS (base + 0x5bc#64) (base + 0x5c0#64)
  wp_step
  wp_step
  wp_step
  wp_step
  nstepI n_insB15 (base + 0x5d0#64) (base + 0x5d4#64)
  wp_step
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?hx26, ?hv30, ?hrest⟩, Entails.refl _⟩
  case hx26 =>
    refine Eq.trans (by wp_norm_lhs) ?_
    generalize lane32 (s.readVReg128 14#5) 0 = w
    bv_decide
  case hv30 =>
    refine Eq.trans (congrArg (fun v => laneN v 15) (by wp_norm_lhs)) ?_
    show lane8 (setLane8_15 _ _) (15 : Fin 16) = _
    rw [lane8_setLane8_15]
    simp only [show ((15 : Fin 16) : Nat) = 15 from rfl, ↓reduceIte, prevA]
    generalize s.readReg64 .x24 = x
    by_cases h : x = 0#64 <;> simp [h]
  case hrest =>
    and_intros <;> wp_norm_lhs

/-- **Theorem 2 (Mode 0→2 entry):** `.Lenter_utf8_nobs` (`0x5bc`) → `.Lutf8_nobs_do_utf8` (`0x608`).
    Extracts `baseIdx` from `s14` into `x26` (sign-extended), loads `0x02` into `v30.b[15]`, and
    converts `Utf8Inv bs v12 v13 0` into `Utf8DeferredInv bs v12 v13 v30` while preserving `v0..v7` (nibbles),
    `CommonConsts`, `sp`, `enterUtf8KeptGprs`, `enterUtf8KeptVregs`, and `P`. -/
theorem enter_utf8_nobs_spec (base lutBase : BitVec 64) (s : State) (P : SepProp)
    (bs : List UInt8) (baseIdx : BitVec 32)
    (hpc : s.pc = base + Stage1Labels.enter_utf8_nobs) (hrun : s.status = .Running)
    (hc : CommonConsts lutBase s)
    (hv14 : s.readVReg128 14#5 = splat32 baseIdx)
    (hx24 : s.readReg64 .x24 = 0#64)
    (hinv : Utf8Inv bs (s.readVReg128 12#5) (s.readVReg128 13#5) 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.utf8_nobs_do_utf8) s P
      (sepPost (fun sf =>
          (sf.readReg64 .x26).truncate 32 = baseIdx ∧
          sf.readReg64 .x26 = baseIdx.signExtend 64 ∧
          Utf8DeferredInv bs (sf.readVReg128 12#5) (sf.readVReg128 13#5) (sf.readVReg128 30#5) ∧
          CommonConsts lutBase sf ∧
          sf.sp = s.sp ∧
          GprsEq enterUtf8KeptGprs s sf ∧
          VregsEq enterUtf8KeptVregs s sf) P) := by
  refine SepWP.mono (enter_utf8_nobs_exec base s P hpc hrun) ?_
  intro sf Pf _ _ ⟨⟨ex26, ev30, esp, eg, ev⟩, hent⟩
  have hcc : CommonConsts lutBase sf :=
    hc.of_frame (eg.mono commonConstGprs_sub_enter) (ev.mono (by decide))
  have hx26 : sf.readReg64 .x26 = baseIdx.signExtend 64 := by rw [ex26, hv14, lane32_splat32]
  refine ⟨⟨?_, hx26, ?_, hcc, esp, eg, ev⟩, hent⟩
  · rw [hx26]; bv_decide
  · rw [ev 12#5 (by decide), ev 13#5 (by decide)]
    apply utf8Deferred_of_nobs hinv
    rw [ev30, hx24]; rfl

/-! ## Part 6: Mode 2 nibble split (`.Lprocess_utf8_nobs` → `.Lutf8_nobs_do_utf8`) -/

private theorem process_utf8_nobs_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.process_utf8_nobs) (hrun : s.status = .Running) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.utf8_nobs_do_utf8) s P
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = ushr16_4 (s.readVReg128 0#5) ∧
          sf.readVReg128 1#5 = ushr16_4 (s.readVReg128 1#5) ∧
          sf.readVReg128 2#5 = ushr16_4 (s.readVReg128 2#5) ∧
          sf.readVReg128 3#5 = ushr16_4 (s.readVReg128 3#5) ∧
          sf.readVReg128 4#5 = s.readVReg128 0#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 5#5 = s.readVReg128 1#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 6#5 = s.readVReg128 2#5 &&& s.readVReg128 25#5 ∧
          sf.readVReg128 7#5 = s.readVReg128 3#5 &&& s.readVReg128 25#5 ∧
          sf.sp = s.sp ∧
          GprsEq allLiveGprs s sf ∧
          VregsEq nibblesKeptVregs s sf) P) := by
  change s.pc = base + 0x5e8#64 at hpc
  show SepWP _ (base + 0x608#64) _ _ _
  have := stage1_fetch base stage1_decode_0x5e8
  have := stage1_fetch base stage1_decode_0x5ec
  have := stage1_fetch base stage1_decode_0x5f0
  have := stage1_fetch base stage1_decode_0x5f4
  have := stage1_fetch base stage1_decode_0x5f8
  have := stage1_fetch base stage1_decode_0x5fc
  have := stage1_fetch base stage1_decode_0x600
  have := stage1_fetch base stage1_decode_0x604
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allLiveGprs, nibblesKeptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_and16 (base + 0x5e8#64) (base + 0x5ec#64)
  nstep2 n_and16 (base + 0x5ec#64) (base + 0x5f0#64)
  nstep2 n_and16 (base + 0x5f0#64) (base + 0x5f4#64)
  nstep2 n_and16 (base + 0x5f4#64) (base + 0x5f8#64)
  nstep1 n_ushr16_4 (base + 0x5f8#64) (base + 0x5fc#64)
  nstep1 n_ushr16_4 (base + 0x5fc#64) (base + 0x600#64)
  nstep1 n_ushr16_4 (base + 0x600#64) (base + 0x604#64)
  nstep1 n_ushr16_4 (base + 0x604#64) (base + 0x608#64)
  wp_done

/-- **Theorem 3 (Mode 2 nibble split):** `.Lprocess_utf8_nobs` (`0x5e8`) →
    `.Lutf8_nobs_do_utf8` (`0x608`). Extracts `NibbleVecs` into `v0..v3` (high) and `v4..v7`
    (low), preserving `CommonConsts`, `sp`, all live GPRs (`allLiveGprs`), `nibblesKeptVregs`,
    and `P`. -/
theorem process_utf8_nobs_nibbles_spec (base lutBase : BitVec 64) (s : State) (P : SepProp)
    (bytes : Fin 64 → UInt8)
    (hpc : s.pc = base + Stage1Labels.process_utf8_nobs) (hrun : s.status = .Running)
    (hraw : RawBlockVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5)
      (s.readVReg128 2#5) (s.readVReg128 3#5))
    (hc : CommonConsts lutBase s) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.utf8_nobs_do_utf8) s P
      (sepPost (fun sf =>
          NibbleVecs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5) (sf.readVReg128 2#5)
            (sf.readVReg128 3#5) (sf.readVReg128 4#5) (sf.readVReg128 5#5) (sf.readVReg128 6#5)
            (sf.readVReg128 7#5) ∧
          CommonConsts lutBase sf ∧
          sf.sp = s.sp ∧
          GprsEq allLiveGprs s sf ∧
          VregsEq nibblesKeptVregs s sf) P) := by
  refine SepWP.mono (process_utf8_nobs_exec base s P hpc hrun) ?_
  intro sf Pf _ _ ⟨⟨e0, e1, e2, e3, e4, e5, e6, e7, esp, eg, ev⟩, hent⟩
  have hnib : NibbleVecs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5) (sf.readVReg128 2#5)
      (sf.readVReg128 3#5) (sf.readVReg128 4#5) (sf.readVReg128 5#5) (sf.readVReg128 6#5)
      (sf.readVReg128 7#5) :=
    { hi0 := fun i => by rw [e0, lane8_ushr16_4, hraw.b0 i]
      hi1 := fun i => by rw [e1, lane8_ushr16_4, hraw.b1 i]
      hi2 := fun i => by rw [e2, lane8_ushr16_4, hraw.b2 i]
      hi3 := fun i => by rw [e3, lane8_ushr16_4, hraw.b3 i]
      lo0 := fun i => by rw [e4, lane8_and, hc.v25, lane8_splat8, hraw.b0 i]
      lo1 := fun i => by rw [e5, lane8_and, hc.v25, lane8_splat8, hraw.b1 i]
      lo2 := fun i => by rw [e6, lane8_and, hc.v25, lane8_splat8, hraw.b2 i]
      lo3 := fun i => by rw [e7, lane8_and, hc.v25, lane8_splat8, hraw.b3 i] }
  have hcc : CommonConsts lutBase sf :=
    hc.of_frame (eg.mono commonConstGprs_sub_all) (ev.mono (by decide))
  exact ⟨⟨hnib, hcc, esp, eg, ev⟩, hent⟩

/-! ## Part 7: Mode 2 UTF-8 + cls + backslash dispatch (`.Lutf8_nobs_do_utf8`) -/

private theorem utf8_nobs_core_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + Stage1Labels.utf8_nobs_do_utf8) (hrun : s.status = .Running)
    (hv8 : s.readVReg128 8#5 = utf8Tbl1HiVec) (hv9 : s.readVReg128 9#5 = utf8Tbl1LoVec)
    (hv10 : s.readVReg128 10#5 = utf8Tbl2HiVec) (hv11 : s.readVReg128 11#5 = splat8 0x0d#8)
    (hv25 : s.readVReg128 25#5 = splat8 0x0f#8) :
    SepWP (stage1WordsProgram base) (base + 0x6e0#64) s P
      (sepPost (fun sf =>
          sf.readVReg128 12#5 = s.readVReg128 12#5 |||
            slowErrNib (s.readVReg128 30#5) (s.readVReg128 0#5) (s.readVReg128 1#5)
              (s.readVReg128 2#5) (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5)
              (s.readVReg128 6#5) (s.readVReg128 7#5) (s.readVReg128 13#5) ∧
          sf.readVReg128 13#5 = s.readVReg128 3#5 ∧
          sf.readVReg128 30#5 = aVNib (s.readVReg128 3#5) (s.readVReg128 7#5) ∧
          sf.readVReg128 0#5 = s.readVReg128 0#5 ∧
          sf.readVReg128 1#5 = s.readVReg128 1#5 ∧
          sf.readVReg128 2#5 = s.readVReg128 2#5 ∧
          sf.readVReg128 3#5 = s.readVReg128 3#5 ∧
          sf.readVReg128 4#5 = s.readVReg128 4#5 ∧
          sf.readVReg128 5#5 = s.readVReg128 5#5 ∧
          sf.readVReg128 6#5 = s.readVReg128 6#5 ∧
          sf.readVReg128 7#5 = s.readVReg128 7#5 ∧
          sf.sp = s.sp ∧
          GprsEq allLiveGprs s sf ∧
          VregsEq utf8NobsKeptVregs s sf) P) := by
  change s.pc = base + 0x608#64 at hpc
  have := stage1_fetch base stage1_decode_0x608
  have := stage1_fetch base stage1_decode_0x60c
  have := stage1_fetch base stage1_decode_0x610
  have := stage1_fetch base stage1_decode_0x614
  have := stage1_fetch base stage1_decode_0x618
  have := stage1_fetch base stage1_decode_0x61c
  have := stage1_fetch base stage1_decode_0x620
  have := stage1_fetch base stage1_decode_0x624
  have := stage1_fetch base stage1_decode_0x628
  have := stage1_fetch base stage1_decode_0x62c
  have := stage1_fetch base stage1_decode_0x630
  have := stage1_fetch base stage1_decode_0x634
  have := stage1_fetch base stage1_decode_0x638
  have := stage1_fetch base stage1_decode_0x63c
  have := stage1_fetch base stage1_decode_0x640
  have := stage1_fetch base stage1_decode_0x644
  have := stage1_fetch base stage1_decode_0x648
  have := stage1_fetch base stage1_decode_0x64c
  have := stage1_fetch base stage1_decode_0x650
  have := stage1_fetch base stage1_decode_0x654
  have := stage1_fetch base stage1_decode_0x658
  have := stage1_fetch base stage1_decode_0x65c
  have := stage1_fetch base stage1_decode_0x660
  have := stage1_fetch base stage1_decode_0x664
  have := stage1_fetch base stage1_decode_0x668
  have := stage1_fetch base stage1_decode_0x66c
  have := stage1_fetch base stage1_decode_0x670
  have := stage1_fetch base stage1_decode_0x674
  have := stage1_fetch base stage1_decode_0x678
  have := stage1_fetch base stage1_decode_0x67c
  have := stage1_fetch base stage1_decode_0x680
  have := stage1_fetch base stage1_decode_0x684
  have := stage1_fetch base stage1_decode_0x688
  have := stage1_fetch base stage1_decode_0x68c
  have := stage1_fetch base stage1_decode_0x690
  have := stage1_fetch base stage1_decode_0x694
  have := stage1_fetch base stage1_decode_0x698
  have := stage1_fetch base stage1_decode_0x69c
  have := stage1_fetch base stage1_decode_0x6a0
  have := stage1_fetch base stage1_decode_0x6a4
  have := stage1_fetch base stage1_decode_0x6a8
  have := stage1_fetch base stage1_decode_0x6ac
  have := stage1_fetch base stage1_decode_0x6b0
  have := stage1_fetch base stage1_decode_0x6b4
  have := stage1_fetch base stage1_decode_0x6b8
  have := stage1_fetch base stage1_decode_0x6bc
  have := stage1_fetch base stage1_decode_0x6c0
  have := stage1_fetch base stage1_decode_0x6c4
  have := stage1_fetch base stage1_decode_0x6c8
  have := stage1_fetch base stage1_decode_0x6cc
  have := stage1_fetch base stage1_decode_0x6d0
  have := stage1_fetch base stage1_decode_0x6d4
  have := stage1_fetch base stage1_decode_0x6d8
  have := stage1_fetch base stage1_decode_0x6dc
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allLiveGprs, utf8NobsKeptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_tbl16 (base + 0x608#64) (base + 0x60c#64)
  nstep2 n_tbl16 (base + 0x60c#64) (base + 0x610#64)
  nstep2 n_tbl16 (base + 0x610#64) (base + 0x614#64)
  nstep2 n_tbl16 (base + 0x614#64) (base + 0x618#64)
  nstep2 n_tbl16 (base + 0x618#64) (base + 0x61c#64)
  nstep2 n_tbl16 (base + 0x61c#64) (base + 0x620#64)
  nstep2 n_tbl16 (base + 0x620#64) (base + 0x624#64)
  nstep2 n_tbl16 (base + 0x624#64) (base + 0x628#64)
  nstep2 n_and16 (base + 0x628#64) (base + 0x62c#64)
  nstep2 n_and16 (base + 0x62c#64) (base + 0x630#64)
  nstep2 n_and16 (base + 0x630#64) (base + 0x634#64)
  nstep2 n_and16 (base + 0x634#64) (base + 0x638#64)
  nstep2 n_ext16 (base + 0x638#64) (base + 0x63c#64)
  nstep2 n_ext16 (base + 0x63c#64) (base + 0x640#64)
  nstep2 n_ext16 (base + 0x640#64) (base + 0x644#64)
  nstep2 n_ext16 (base + 0x644#64) (base + 0x648#64)
  nstep1 n_mov16 (base + 0x648#64) (base + 0x64c#64)
  nstep2 n_tbl16 (base + 0x64c#64) (base + 0x650#64)
  nstep2 n_tbl16 (base + 0x650#64) (base + 0x654#64)
  nstep2 n_tbl16 (base + 0x654#64) (base + 0x658#64)
  nstep2 n_tbl16 (base + 0x658#64) (base + 0x65c#64)
  nstep2 n_and16 (base + 0x65c#64) (base + 0x660#64)
  nstep2 n_and16 (base + 0x660#64) (base + 0x664#64)
  nstep2 n_and16 (base + 0x664#64) (base + 0x668#64)
  nstep2 n_and16 (base + 0x668#64) (base + 0x66c#64)
  nstep2 n_ext16 (base + 0x66c#64) (base + 0x670#64)
  nstep2 n_ext16 (base + 0x670#64) (base + 0x674#64)
  nstep2 n_ext16 (base + 0x674#64) (base + 0x678#64)
  nstep2 n_ext16 (base + 0x678#64) (base + 0x67c#64)
  nstep2 n_cmhi16 (base + 0x67c#64) (base + 0x680#64)
  nstep2 n_cmeq16 (base + 0x680#64) (base + 0x684#64)
  nstep2 n_cmhi16 (base + 0x684#64) (base + 0x688#64)
  nstep2 n_cmeq16 (base + 0x688#64) (base + 0x68c#64)
  nstep2 n_orr16 (base + 0x68c#64) (base + 0x690#64)
  nstep2 n_orr16 (base + 0x690#64) (base + 0x694#64)
  nstep2 n_add16 (base + 0x694#64) (base + 0x698#64)
  nstep2 n_add16 (base + 0x698#64) (base + 0x69c#64)
  nstep2 n_ext16 (base + 0x69c#64) (base + 0x6a0#64)
  nstep2 n_ext16 (base + 0x6a0#64) (base + 0x6a4#64)
  nstep2 n_ext16 (base + 0x6a4#64) (base + 0x6a8#64)
  nstep2 n_ext16 (base + 0x6a8#64) (base + 0x6ac#64)
  nstep2 n_cmhi16 (base + 0x6ac#64) (base + 0x6b0#64)
  nstep2 n_cmeq16 (base + 0x6b0#64) (base + 0x6b4#64)
  nstep2 n_cmhi16 (base + 0x6b4#64) (base + 0x6b8#64)
  nstep2 n_cmeq16 (base + 0x6b8#64) (base + 0x6bc#64)
  nstep2 n_orr16 (base + 0x6bc#64) (base + 0x6c0#64)
  nstep2 n_orr16 (base + 0x6c0#64) (base + 0x6c4#64)
  nstep2 n_add16 (base + 0x6c4#64) (base + 0x6c8#64)
  nstep2 n_add16 (base + 0x6c8#64) (base + 0x6cc#64)
  nstep2 n_orr16 (base + 0x6cc#64) (base + 0x6d0#64)
  nstep2 n_orr16 (base + 0x6d0#64) (base + 0x6d4#64)
  nstep2 n_orr16 (base + 0x6d4#64) (base + 0x6d8#64)
  nstep2 n_orr16 (base + 0x6d8#64) (base + 0x6dc#64)
  nstep1 n_mov16 (base + 0x6dc#64) (base + 0x6e0#64)
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?v12, ?v13, ?v30, ?rest⟩, Entails.refl _⟩
  case v12 =>
    refine Eq.trans (by wp_norm_lhs) ?_
    rfl
  case v13 => wp_norm_lhs
  case v30 =>
    refine Eq.trans (by wp_norm_lhs) ?_
    rfl
  case rest =>
    and_intros <;>
      first
        | wp_norm_lhs
        | exact Eq.trans (by wp_norm_lhs) (Eq.symm (by assumption))

private theorem utf8_nobs_cls_exec (base : BitVec 64) (s : State) (P : SepProp)
    (hpc : s.pc = base + 0x6e0#64) (hrun : s.status = .Running)
    (hv26 : s.readVReg128 26#5 = lowTblVecNobs)
    (hv27 : s.readVReg128 27#5 = highTblVecNobs) :
    let c0 := clsVecNobs (s.readVReg128 0#5) (s.readVReg128 4#5)
    let c1 := clsVecNobs (s.readVReg128 1#5) (s.readVReg128 5#5)
    let c2 := clsVecNobs (s.readVReg128 2#5) (s.readVReg128 6#5)
    let c3 := clsVecNobs (s.readVReg128 3#5) (s.readVReg128 7#5)
    let tstZero := ((lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 0 |||
        lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 1) &&& 0x4040404040404040#64) == 0#64
    SepWP (stage1WordsProgram base)
      (if tstZero then base + 0x730#64 else base + Stage1Labels.utf8_switch_to_bs) s P
      (sepPost (fun sf =>
          sf.readVReg128 0#5 = c0 ∧
          sf.readVReg128 1#5 = c1 ∧
          sf.readVReg128 2#5 = c2 ∧
          sf.readVReg128 3#5 = c3 ∧
          sf.readReg64 .x15 = (lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 0 |||
            lane64 ((c0 ||| c1) ||| (c2 ||| c3)) 1) ∧
          sf.sp = s.sp ∧
          GprsEq allLiveGprs s sf ∧
          VregsEq nibblesKeptVregs s sf) P) := by
  dsimp only
  have := stage1_fetch base stage1_decode_0x6e0
  have := stage1_fetch base stage1_decode_0x6e4
  have := stage1_fetch base stage1_decode_0x6e8
  have := stage1_fetch base stage1_decode_0x6ec
  have := stage1_fetch base stage1_decode_0x6f0
  have := stage1_fetch base stage1_decode_0x6f4
  have := stage1_fetch base stage1_decode_0x6f8
  have := stage1_fetch base stage1_decode_0x6fc
  have := stage1_fetch base stage1_decode_0x700
  have := stage1_fetch base stage1_decode_0x704
  have := stage1_fetch base stage1_decode_0x708
  have := stage1_fetch base stage1_decode_0x70c
  have := stage1_fetch base stage1_decode_0x710
  have := stage1_fetch base stage1_decode_0x714
  have := stage1_fetch base stage1_decode_0x718
  have := stage1_fetch base stage1_decode_0x71c
  have := stage1_fetch base stage1_decode_0x720
  have := stage1_fetch base stage1_decode_0x724
  have := stage1_fetch base stage1_decode_0x728
  have := stage1_fetch base stage1_decode_0x72c
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, allLiveGprs, nibblesKeptVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstep2 n_tbl16 (base + 0x6e0#64) (base + 0x6e4#64)
  nstep2 n_tbl16 (base + 0x6e4#64) (base + 0x6e8#64)
  nstep2 n_tbl16 (base + 0x6e8#64) (base + 0x6ec#64)
  nstep2 n_tbl16 (base + 0x6ec#64) (base + 0x6f0#64)
  nstep2 n_tbl16 (base + 0x6f0#64) (base + 0x6f4#64)
  nstep2 n_tbl16 (base + 0x6f4#64) (base + 0x6f8#64)
  nstep2 n_tbl16 (base + 0x6f8#64) (base + 0x6fc#64)
  nstep2 n_tbl16 (base + 0x6fc#64) (base + 0x700#64)
  nstep2 n_and16 (base + 0x700#64) (base + 0x704#64)
  nstep2 n_and16 (base + 0x704#64) (base + 0x708#64)
  nstep2 n_and16 (base + 0x708#64) (base + 0x70c#64)
  nstep2 n_and16 (base + 0x70c#64) (base + 0x710#64)
  nstep2 n_orr16 (base + 0x710#64) (base + 0x714#64)
  nstep2 n_orr16 (base + 0x714#64) (base + 0x718#64)
  nstep2 n_orr16 (base + 0x718#64) (base + 0x71c#64)
  nstepR n_fmovXD (base + 0x71c#64) (base + 0x720#64)
  nstepR n_umovD1 (base + 0x720#64) (base + 0x724#64)
  wp_step
  wp_step
  wp_step
  by_cases hz : ((lane64 ((clsVecNobs (s.readVReg128 0#5) (s.readVReg128 4#5) |||
          clsVecNobs (s.readVReg128 1#5) (s.readVReg128 5#5)) |||
        (clsVecNobs (s.readVReg128 2#5) (s.readVReg128 6#5) |||
          clsVecNobs (s.readVReg128 3#5) (s.readVReg128 7#5))) 0 |||
      lane64 ((clsVecNobs (s.readVReg128 0#5) (s.readVReg128 4#5) |||
          clsVecNobs (s.readVReg128 1#5) (s.readVReg128 5#5)) |||
        (clsVecNobs (s.readVReg128 2#5) (s.readVReg128 6#5) |||
          clsVecNobs (s.readVReg128 3#5) (s.readVReg128 7#5))) 1) &&&
        0x4040404040404040#64) = 0#64
  · have hbeq : (((lane64 ((clsVecNobs (s.readVReg128 0#5) (s.readVReg128 4#5) |||
          clsVecNobs (s.readVReg128 1#5) (s.readVReg128 5#5)) |||
        (clsVecNobs (s.readVReg128 2#5) (s.readVReg128 6#5) |||
          clsVecNobs (s.readVReg128 3#5) (s.readVReg128 7#5))) 0 |||
      lane64 ((clsVecNobs (s.readVReg128 0#5) (s.readVReg128 4#5) |||
          clsVecNobs (s.readVReg128 1#5) (s.readVReg128 5#5)) |||
        (clsVecNobs (s.readVReg128 2#5) (s.readVReg128 6#5) |||
          clsVecNobs (s.readVReg128 3#5) (s.readVReg128 7#5))) 1) &&&
        0x4040404040404040#64) == 0#64) = true := beq_iff_eq.mpr hz
    simp only [hbeq, ↓reduceIte]
    have hbeq' : (((lane64 ((tbl16 highTblVecNobs (s.readVReg128 0#5) &&& tbl16 lowTblVecNobs (s.readVReg128 4#5) |||
          tbl16 highTblVecNobs (s.readVReg128 1#5) &&& tbl16 lowTblVecNobs (s.readVReg128 5#5)) |||
        (tbl16 highTblVecNobs (s.readVReg128 2#5) &&& tbl16 lowTblVecNobs (s.readVReg128 6#5) |||
          tbl16 highTblVecNobs (s.readVReg128 3#5) &&& tbl16 lowTblVecNobs (s.readVReg128 7#5))) 0 |||
      lane64 ((tbl16 highTblVecNobs (s.readVReg128 0#5) &&& tbl16 lowTblVecNobs (s.readVReg128 4#5) |||
          tbl16 highTblVecNobs (s.readVReg128 1#5) &&& tbl16 lowTblVecNobs (s.readVReg128 5#5)) |||
        (tbl16 highTblVecNobs (s.readVReg128 2#5) &&& tbl16 lowTblVecNobs (s.readVReg128 6#5) |||
          tbl16 highTblVecNobs (s.readVReg128 3#5) &&& tbl16 lowTblVecNobs (s.readVReg128 7#5))) 1) &&&
        0x4040404040404040#64) == 0#64) = true := hbeq
    simp only [hbeq', not_true_eq_false, ↓reduceIte]
    refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨?_, Entails.refl _⟩
    and_intros <;> first | wp_norm_lhs | exact Eq.trans (by wp_norm_lhs) (Eq.symm (by assumption)) | rfl | exact Eq.trans (by wp_norm_lhs) rfl
  · have hbeq : (((lane64 ((clsVecNobs (s.readVReg128 0#5) (s.readVReg128 4#5) |||
          clsVecNobs (s.readVReg128 1#5) (s.readVReg128 5#5)) |||
        (clsVecNobs (s.readVReg128 2#5) (s.readVReg128 6#5) |||
          clsVecNobs (s.readVReg128 3#5) (s.readVReg128 7#5))) 0 |||
      lane64 ((clsVecNobs (s.readVReg128 0#5) (s.readVReg128 4#5) |||
          clsVecNobs (s.readVReg128 1#5) (s.readVReg128 5#5)) |||
        (clsVecNobs (s.readVReg128 2#5) (s.readVReg128 6#5) |||
          clsVecNobs (s.readVReg128 3#5) (s.readVReg128 7#5))) 1) &&&
        0x4040404040404040#64) == 0#64) = false := beq_false_of_ne hz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    have hbeq' : (((lane64 ((tbl16 highTblVecNobs (s.readVReg128 0#5) &&& tbl16 lowTblVecNobs (s.readVReg128 4#5) |||
          tbl16 highTblVecNobs (s.readVReg128 1#5) &&& tbl16 lowTblVecNobs (s.readVReg128 5#5)) |||
        (tbl16 highTblVecNobs (s.readVReg128 2#5) &&& tbl16 lowTblVecNobs (s.readVReg128 6#5) |||
          tbl16 highTblVecNobs (s.readVReg128 3#5) &&& tbl16 lowTblVecNobs (s.readVReg128 7#5))) 0 |||
      lane64 ((tbl16 highTblVecNobs (s.readVReg128 0#5) &&& tbl16 lowTblVecNobs (s.readVReg128 4#5) |||
          tbl16 highTblVecNobs (s.readVReg128 1#5) &&& tbl16 lowTblVecNobs (s.readVReg128 5#5)) |||
        (tbl16 highTblVecNobs (s.readVReg128 2#5) &&& tbl16 lowTblVecNobs (s.readVReg128 6#5) |||
          tbl16 highTblVecNobs (s.readVReg128 3#5) &&& tbl16 lowTblVecNobs (s.readVReg128 7#5))) 1) &&&
        0x4040404040404040#64) == 0#64) = false := hbeq
    simp only [hbeq', Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨?_, Entails.refl _⟩
    and_intros <;> first | wp_norm_lhs | exact Eq.trans (by wp_norm_lhs) (Eq.symm (by assumption)) | rfl | exact Eq.trans (by wp_norm_lhs) rfl

/-- Mode 2 no-backslash fall-through (`0x730` → `0x744`): clears the bitmap word of the block and
    updates the clean-block counter `x19`. -/
private theorem utf8_nobs_mark_exec (base : BitVec 64) (s : State) (F : SepProp)
    (spv bmap bmapAddr bmOld : BitVec 64)
    (hpc : s.pc = base + 0x730#64) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hcell : bmap + (s.readReg64 .x26).sshiftRight 3 + 32#64 = bmapAddr) :
    SepWP (stage1WordsProgram base) (base + 0x744#64) s
      (((spv + 32#64) ↦₆₄ bmap) ∗ (bmapAddr ↦₆₄ bmOld) ∗ F)
      (sepPost (fun sf =>
          sf.readReg64 .x19 = (if s.readReg64 .x15 &&& 0x8080808080808080#64 = 0#64
            then s.readReg64 .x19 + 1#64 else 0#64) ∧
          sf.readReg64 .x24 = s.readReg64 .x24 ∧
          sf.readReg64 .x26 = s.readReg64 .x26 ∧
          sf.sp = s.sp ∧
          GprsEq utf8NobsKeptGprs s sf ∧
          VregsEq allVregsU s sf)
        (((spv + 32#64) ↦₆₄ bmap) ∗ (bmapAddr ↦₆₄ 0#64) ∗ F)) := by
  subst hcell
  have := stage1_fetch base stage1_decode_0x730
  have := stage1_fetch base stage1_decode_0x734
  have := stage1_fetch base stage1_decode_0x738
  have := stage1_fetch base stage1_decode_0x73c
  have := stage1_fetch base stage1_decode_0x740
  generalize stage1WordsProgram base = prog at *
  simp only [GprsEq, VregsEq, utf8NobsKeptGprs, allVregsU,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  subst hsp
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs)
    ⟨⟨?x19, by wp_norm_lhs, by wp_norm_lhs, rfl, ?rest⟩, Entails.refl _⟩
  case rest => and_intros <;> wp_norm_lhs
  case x19 =>
    refine Eq.trans (by wp_norm_lhs) ?_
    generalize s.readReg64 (Reg.gpr 15#5) &&& 9259542123273814144#64 = x
    by_cases hx : x = 0#64 <;> simp [hx]

private theorem utf8_switch_to_bs_exec (base : BitVec 64) (s : State) (F : SepProp)
    (spv bmap extra bsStart : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.utf8_switch_to_bs) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64) :
    SepWP (stage1WordsProgram base) (base + Stage1Labels.bs_3mask) s
      (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗ ((extra + 8#64) ↦₆₄ bsStart) ∗ F)
      (sepPost (fun sf =>
          sf.readReg64 .x24 = materializeIncomplete (s.readVReg128 13#5) (s.readVReg128 30#5) ∧
          sf.readReg64 .x26 =
            bmap + (((s.readReg64 .x26).truncate 32 + 256#32).zeroExtend 64 >>> 3) ∧
          sf.readReg64 .x19 = 0#64 ∧
          sf.readVReg128 14#5 = splat32 ((s.readReg64 .x26).truncate 32) ∧
          sf.readVReg128 15#5 = splat32 ((s.readReg64 .x26).truncate 32 + 32#32) ∧
          sf.readVReg128 29#5 = splat8 0x5c#8 ∧
          sf.readVReg128 30#5 = splat8 0x60#8 ∧
          sf.readVReg128 11#5 = splat32 64#32 ∧
          sf.readVReg128 0#5 = s.readVReg128 0#5 ∧
          sf.readVReg128 1#5 = s.readVReg128 1#5 ∧
          sf.readVReg128 2#5 = s.readVReg128 2#5 ∧
          sf.readVReg128 3#5 = s.readVReg128 3#5 ∧
          sf.readVReg128 12#5 = s.readVReg128 12#5 ∧
          sf.readVReg128 13#5 = s.readVReg128 13#5 ∧
          sf.sp = s.sp ∧
          GprsEq utf8NobsKeptGprs s sf ∧
          VregsEq commonConstVregs s sf)
        (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗
          ((extra + 8#64) ↦₆₄
            (if bsStart.ult (((s.readReg64 .x26).truncate 32 + 256#32).zeroExtend 64) then bsStart
              else ((s.readReg64 .x26).truncate 32 + 256#32).zeroExtend 64)) ∗ F)) := by
  change s.pc = base + 0xb78#64 at hpc
  show SepWP _ (base + 0xc5c#64) _ _ _
  have := stage1_fetch base stage1_decode_0xb78
  have := stage1_fetch base stage1_decode_0xb7c
  have := stage1_fetch base stage1_decode_0xb80
  have := stage1_fetch base stage1_decode_0xb84
  have := stage1_fetch base stage1_decode_0xb88
  have := stage1_fetch base stage1_decode_0xb8c
  have := stage1_fetch base stage1_decode_0xb90
  have := stage1_fetch base stage1_decode_0xb94
  have := stage1_fetch base stage1_decode_0xb98
  have := stage1_fetch base stage1_decode_0xb9c
  have := stage1_fetch base stage1_decode_0xba0
  have := stage1_fetch base stage1_decode_0xba4
  have := stage1_fetch base stage1_decode_0xba8
  have := stage1_fetch base stage1_decode_0xbac
  have := stage1_fetch base stage1_decode_0xbb0
  have := stage1_fetch base stage1_decode_0xbb4
  have := stage1_fetch base stage1_decode_0xbb8
  have := stage1_fetch base stage1_decode_0xbbc
  have := stage1_fetch base stage1_decode_0xbc0
  have := stage1_fetch base stage1_decode_0xbc4
  have := stage1_fetch base stage1_decode_0xbc8
  have := stage1_fetch base stage1_decode_0xbcc
  have := stage1_fetch base stage1_decode_0xbd0
  have := stage1_fetch base stage1_decode_0xbd4
  have := stage1_fetch base stage1_decode_0xbd8
  have := stage1_fetch base stage1_decode_0xbdc
  generalize stage1WordsProgram base = prog at *
  subst hsp
  simp only [GprsEq, VregsEq, utf8NobsKeptGprs, commonConstVregs,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine SepWP.congr_state (state_setPC_self hpc) ?_
  nstepR n_umovB15 (base + 0xb78#64) (base + 0xb7c#64)
  nstepR n_umovS3 (base + 0xb7c#64) (base + 0xb80#64)
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  nstepR n_dup4s (base + 0xba4#64) (base + 0xba8#64)
  wp_step
  nstepR n_dup4s (base + 0xbac#64) (base + 0xbb0#64)
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  wp_step
  rw [← State.setMem_setPC]
  nstep0 n_movi16b (base + 0xbd0#64) (base + 0xbd4#64)
  nstep0 n_movi16b (base + 0xbd4#64) (base + 0xbd8#64)
  nstep0 n_movi4s (base + 0xbd8#64) (base + 0xbdc#64)
  wp_step
  refine SepWP.done (by wp_norm_lhs) (by wp_norm_lhs) ⟨⟨?x24, ?x26, ?x19, ?v14, ?v15, ?rest⟩, Entails.refl _⟩
  case x24 =>
    refine Eq.trans (by wp_norm_lhs) ?_
    exact (x24_out_8000 (s.readVReg128 13#5) (lane8 (s.readVReg128 30#5) 15)).trans
      (incH_eq_materialize (s.readVReg128 13#5) (s.readVReg128 30#5))
  case x26 => wp_norm_lhs
  case x19 => wp_norm_lhs
  case v14 => wp_norm_lhs
  case v15 =>
    refine Eq.trans (by wp_norm_lhs) ?_
    congr 1
  case rest =>
    and_intros <;> first | wp_norm_lhs | rfl

/-- **Theorem 4 (Mode 2 UTF-8 + cls + backslash switch):** `.Lutf8_nobs_do_utf8` (`0x608`) →
    either `base + 0x744#64` (if `hasBackslash bytes = false`) or `.Lbs_3mask` (`0xc5c`, via
    `.Lutf8_switch_to_bs` `0xb78..0xbdc`, if `hasBackslash bytes = true`).
    Computes `ClsVecsNobs bytes` into `v0..v3` and advances the UTF-8 state by `List.ofFn bytes`.
    * No backslash (`0x730..0x740`): clears the block's backslash-bitmap word
      (`bmapAddr ↦ 0`) and updates the clean-block counter `x19`; stays in Mode 2.
    * Backslash: switches all Mode 2 state (`Utf8DeferredInv`, `x26`, `v11/v29/v30`) to Mode 1
      (`Utf8Inv`, `v14/v15`, `v11/v29/v30`), retargets `x26` to the bitmap cursor, publishes
      `bs_start := min_u(bs_start, x26 + 256)` and resets `x19`.
    Preserves `CommonConsts`, `sp`, `utf8NobsKeptGprs`, and `P`. -/
theorem utf8_nobs_utf8_cls_spec (base lutBase : BitVec 64) (s : State) (P : SepProp)
    (bs : List UInt8) (bytes : Fin 64 → UInt8) (baseIdx : BitVec 32)
    (spv bmap extra bsStart bmapAddr bmOld : BitVec 64)
    (hpc : s.pc = base + Stage1Labels.utf8_nobs_do_utf8) (hrun : s.status = .Running)
    (hsp : s.sp = spv) (halign : spv &&& 0xf#64 = 0#64)
    (hcell : bmap + (s.readReg64 .x26).sshiftRight 3 + 32#64 = bmapAddr)
    (hnib : NibbleVecs bytes (s.readVReg128 0#5) (s.readVReg128 1#5) (s.readVReg128 2#5)
      (s.readVReg128 3#5) (s.readVReg128 4#5) (s.readVReg128 5#5) (s.readVReg128 6#5)
      (s.readVReg128 7#5))
    (hc : CommonConsts lutBase s)
    (hv11 : s.readVReg128 11#5 = splat8 0x0d#8)
    (hx26 : (s.readReg64 .x26).truncate 32 = baseIdx)
    (hinv : Utf8DeferredInv bs (s.readVReg128 12#5) (s.readVReg128 13#5) (s.readVReg128 30#5)) :
    SepWP (stage1WordsProgram base)
      (if hasBackslash bytes then base + Stage1Labels.bs_3mask else base + 0x744#64) s
      (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗ ((extra + 8#64) ↦₆₄ bsStart) ∗
        (bmapAddr ↦₆₄ bmOld) ∗ P)
      (sepPost (fun sf =>
          ClsVecsNobs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5)
            (sf.readVReg128 2#5) (sf.readVReg128 3#5) ∧
          CommonConsts lutBase sf ∧
          sf.sp = s.sp ∧
          GprsEq utf8NobsKeptGprs s sf ∧
          (if hasBackslash bytes then
            Utf8Inv (bs ++ List.ofFn bytes) (sf.readVReg128 12#5) (sf.readVReg128 13#5)
              (sf.readReg64 .x24) ∧
            sf.readVReg128 11#5 = splat32 64#32 ∧
            sf.readVReg128 29#5 = splat8 0x5c#8 ∧
            sf.readVReg128 30#5 = splat8 0x60#8 ∧
            sf.readVReg128 14#5 = splat32 baseIdx ∧
            sf.readVReg128 15#5 = splat32 (baseIdx + 32#32) ∧
            sf.readReg64 .x26 =
              bmap + (((s.readReg64 .x26).truncate 32 + 256#32).zeroExtend 64 >>> 3) ∧
            sf.readReg64 .x19 = 0#64 ∧
            (sf.readReg64 .x24 = 0#64 ∨ sf.readReg64 .x24 &&& 0x8000#64 = 0x8000#64)
          else
            Utf8DeferredInv (bs ++ List.ofFn bytes) (sf.readVReg128 12#5) (sf.readVReg128 13#5)
              (sf.readVReg128 30#5) ∧
            sf.readReg64 .x24 = s.readReg64 .x24 ∧
            VregsEq utf8NobsKeptVregs s sf ∧
            sf.readReg64 .x26 = s.readReg64 .x26 ∧
            sf.readReg64 .x19 =
              (if hasNonAscii bytes then 0#64 else s.readReg64 .x19 + 1#64) ∧
            (∀ i : Fin 16, lane8 (sf.readVReg128 13#5) i =
              (bytes ⟨48 + i.val, by omega⟩).toBitVec >>> 4)))
        (if hasBackslash bytes then
          ((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗
            ((extra + 8#64) ↦₆₄
              (if bsStart.ult (((s.readReg64 .x26).truncate 32 + 256#32).zeroExtend 64) then bsStart
                else ((s.readReg64 .x26).truncate 32 + 256#32).zeroExtend 64)) ∗
            (bmapAddr ↦₆₄ bmOld) ∗ P
        else
          ((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗ ((extra + 8#64) ↦₆₄ bsStart) ∗
            (bmapAddr ↦₆₄ 0#64) ∗ P)) := by
  refine SepWP.seq (utf8_nobs_core_exec base s _ hpc hrun hc.v8 hc.v9 hc.v10 hv11 hc.v25) ?_
  intro sm Pm hpcm hrunm ⟨⟨m12, m13, m30, m0, m1, m2, m3, m4, m5, m6, m7, msp, mg, mv⟩, hentm⟩
  have hcm : CommonConsts lutBase sm :=
    hc.of_frame (mg.mono commonConstGprs_sub_all) (mv.mono (by decide))
  have hdefM : Utf8DeferredInv (bs ++ List.ofFn bytes)
      (sm.readVReg128 12#5) (sm.readVReg128 13#5) (sm.readVReg128 30#5) := by
    have hE := slowErrNib_zero_iff bytes (s.readVReg128 30#5) _ _ _ _ _ _ _ _
      (s.readVReg128 13#5) (laneN (s.readVReg128 30#5) 15) hnib rfl
    have bh3 : ∀ i : Fin 16, lane8 (s.readVReg128 3#5) i = bN bytes (48 + i.val) >>> 4 :=
      fun i => by simp [bN, show 48 + i.val < 64 by omega, hnib.hi3 i]
    have bl3 : ∀ i : Fin 16, lane8 (s.readVReg128 7#5) i = bN bytes (48 + i.val) &&& 0x0f#8 :=
      fun i => by simp [bN, show 48 + i.val < 64 by omega, hnib.lo3 i]
    have H3 := laneN_hiNib bytes (s.readVReg128 13#5) (s.readVReg128 3#5) 48 bh3
    have l13 : laneN (s.readVReg128 3#5) 13 = bN bytes 61 >>> 4 := by
      simpa [hiS] using H3 13 (by omega)
    have l14 : laneN (s.readVReg128 3#5) 14 = bN bytes 62 >>> 4 := by
      simpa [hiS] using H3 14 (by omega)
    have l15 : laneN (s.readVReg128 3#5) 15 = bN bytes 63 >>> 4 := by
      simpa [hiS] using H3 15 (by omega)
    have hA : laneN (aVNib (s.readVReg128 3#5) (s.readVReg128 7#5)) 15 =
        utf8Byte1A (bN bytes 63) := by
      have := laneN_aVNib bytes (laneN (s.readVReg128 30#5) 15) (s.readVReg128 3#5)
        (s.readVReg128 7#5) 48 bh3 bl3 15 (by omega)
      simpa [aSA] using this
    rw [m12, m13, m30]
    exact utf8Deferred_step bytes _ _ _ hinv hE l13 l14 l15 hA
  have hnibM : NibbleVecs bytes (sm.readVReg128 0#5) (sm.readVReg128 1#5) (sm.readVReg128 2#5)
      (sm.readVReg128 3#5) (sm.readVReg128 4#5) (sm.readVReg128 5#5) (sm.readVReg128 6#5)
      (sm.readVReg128 7#5) := by
    rw [m0, m1, m2, m3, m4, m5, m6, m7]; exact hnib
  have hclsM := ClsVecsNobs.of_nibbles hnibM
  have hclsIff := backslash_test_iff bytes _ _ _ _ hclsM
  have h2 := utf8_nobs_cls_exec base sm
    (((spv + 32#64) ↦₆₄ bmap) ∗ ((spv + 40#64) ↦₆₄ extra) ∗ ((extra + 8#64) ↦₆₄ bsStart) ∗
      (bmapAddr ↦₆₄ bmOld) ∗ P) hpcm hrunm hcm.v26 hcm.v27
  have hsubN : ∀ r ∈ utf8NobsKeptGprs, r ∈ allLiveGprs :=
    fun r hr => bsUtf8KeptGprs_sub_all r (utf8NobsKeptGprs_sub_bs r hr)
  refine SepWP.weaken_pre hentm ?_
  cases hbs : hasBackslash bytes with
  | false =>
    have hz := hclsIff.mpr hbs
    have hbeq : (((lane64 ((clsVecNobs (sm.readVReg128 0#5) (sm.readVReg128 4#5) |||
            clsVecNobs (sm.readVReg128 1#5) (sm.readVReg128 5#5)) |||
          (clsVecNobs (sm.readVReg128 2#5) (sm.readVReg128 6#5) |||
            clsVecNobs (sm.readVReg128 3#5) (sm.readVReg128 7#5))) 0 |||
        lane64 ((clsVecNobs (sm.readVReg128 0#5) (sm.readVReg128 4#5) |||
            clsVecNobs (sm.readVReg128 1#5) (sm.readVReg128 5#5)) |||
          (clsVecNobs (sm.readVReg128 2#5) (sm.readVReg128 6#5) |||
            clsVecNobs (sm.readVReg128 3#5) (sm.readVReg128 7#5))) 1) &&&
          0x4040404040404040#64) == 0#64) = true := beq_iff_eq.mpr hz
    simp only [hbeq, ↓reduceIte] at h2
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine SepWP.seq h2 ?_
    intro sn Pn hpcn hrunn ⟨⟨n0, n1, n2, n3, n15, nsp, ng, nv⟩, hentn⟩
    refine SepWP.weaken_pre hentn ?_
    have hgn : GprsEq allLiveGprs s sn := mg.trans ng
    have hspn : sn.sp = spv := nsp.trans (msp.trans hsp)
    have hcelln : bmap + (sn.readReg64 .x26).sshiftRight 3 + 32#64 = bmapAddr := by
      rw [hgn .x26 (by simp [allLiveGprs])]; exact hcell
    have hmark := utf8_nobs_mark_exec base sn
      (((spv + 40#64) ↦₆₄ extra) ∗ ((extra + 8#64) ↦₆₄ bsStart) ∗ P)
      spv bmap bmapAddr bmOld hpcn hrunn hspn halign hcelln
    refine SepWP.mono (SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) hmark) ?_
    intro sf Pf _ _ ⟨⟨f19, f24, f26, fsp, fg, fv⟩, hentf⟩
    have hclsF : ClsVecsNobs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5)
        (sf.readVReg128 2#5) (sf.readVReg128 3#5) := by
      rw [fv 0#5 (by decide), fv 1#5 (by decide), fv 2#5 (by decide), fv 3#5 (by decide),
        n0, n1, n2, n3]
      exact hclsM
    have hgf : GprsEq utf8NobsKeptGprs s sf := (hgn.mono hsubN).trans fg
    have hvf : VregsEq utf8NobsKeptVregs s sf :=
      (mv.trans (nv.mono (by decide))).trans (fv.mono (by decide))
    have hcsf : CommonConsts lutBase sf :=
      hc.of_frame (hgf.mono commonConstGprs_sub_nobs) (hvf.mono (by decide))
    have hdefF : Utf8DeferredInv (bs ++ List.ofFn bytes)
        (sf.readVReg128 12#5) (sf.readVReg128 13#5) (sf.readVReg128 30#5) := by
      rw [fv 12#5 (by decide), fv 13#5 (by decide), fv 30#5 (by decide),
        nv 12#5 (by decide), nv 13#5 (by decide), nv 30#5 (by decide)]
      exact hdefM
    have hx19 : sf.readReg64 .x19 =
        (if hasNonAscii bytes then 0#64 else s.readReg64 .x19 + 1#64) := by
      rw [f19, n15, hgn .x19 (by simp [allLiveGprs])]
      have hiff := nonAscii_test_iff bytes _ _ _ _ hclsM
      rcases Bool.eq_false_or_eq_true (hasNonAscii bytes) with hna | hna
      · rw [if_pos hna, if_neg]
        intro h
        have h' := hiff.mp h
        rw [hna] at h'
        cases h'
      · rw [if_pos (hiff.mpr hna), if_neg (by simp [hna])]
    have hv13 : ∀ i : Fin 16, lane8 (sf.readVReg128 13#5) i =
        (bytes ⟨48 + i.val, by omega⟩).toBitVec >>> 4 := by
      intro i
      rw [fv 13#5 (by decide), nv 13#5 (by decide), m13]
      exact hnib.hi3 i
    exact ⟨⟨hclsF, hcsf, fsp.trans (nsp.trans msp), hgf,
      hdefF, f24.trans (hgn .x24 (by simp [allLiveGprs])), hvf,
      f26.trans (hgn .x26 (by simp [allLiveGprs])), hx19, hv13⟩,
      Entails.trans hentf (Entails.of_eq (by ac_rfl))⟩
  | true =>
    have hnz : ((lane64 ((clsVecNobs (sm.readVReg128 0#5) (sm.readVReg128 4#5) |||
            clsVecNobs (sm.readVReg128 1#5) (sm.readVReg128 5#5)) |||
          (clsVecNobs (sm.readVReg128 2#5) (sm.readVReg128 6#5) |||
            clsVecNobs (sm.readVReg128 3#5) (sm.readVReg128 7#5))) 0 |||
        lane64 ((clsVecNobs (sm.readVReg128 0#5) (sm.readVReg128 4#5) |||
            clsVecNobs (sm.readVReg128 1#5) (sm.readVReg128 5#5)) |||
          (clsVecNobs (sm.readVReg128 2#5) (sm.readVReg128 6#5) |||
            clsVecNobs (sm.readVReg128 3#5) (sm.readVReg128 7#5))) 1) &&&
          0x4040404040404040#64) ≠ 0#64 := fun hz => by
      have := hclsIff.mp hz
      rw [hbs] at this
      exact absurd this (by decide)
    have hbeq : (((lane64 ((clsVecNobs (sm.readVReg128 0#5) (sm.readVReg128 4#5) |||
            clsVecNobs (sm.readVReg128 1#5) (sm.readVReg128 5#5)) |||
          (clsVecNobs (sm.readVReg128 2#5) (sm.readVReg128 6#5) |||
            clsVecNobs (sm.readVReg128 3#5) (sm.readVReg128 7#5))) 0 |||
        lane64 ((clsVecNobs (sm.readVReg128 0#5) (sm.readVReg128 4#5) |||
            clsVecNobs (sm.readVReg128 1#5) (sm.readVReg128 5#5)) |||
          (clsVecNobs (sm.readVReg128 2#5) (sm.readVReg128 6#5) |||
            clsVecNobs (sm.readVReg128 3#5) (sm.readVReg128 7#5))) 1) &&&
          0x4040404040404040#64) == 0#64) = false := beq_false_of_ne hnz
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h2
    simp only [↓reduceIte]
    refine SepWP.seq h2 ?_
    intro sn Pn hpcn hrunn ⟨⟨n0, n1, n2, n3, _n15, nsp, ng, nv⟩, hentn⟩
    refine SepWP.weaken_pre hentn ?_
    have hgn : GprsEq allLiveGprs s sn := mg.trans ng
    have hspn : sn.sp = spv := nsp.trans (msp.trans hsp)
    have hclsN : ClsVecsNobs bytes (sn.readVReg128 0#5) (sn.readVReg128 1#5)
        (sn.readVReg128 2#5) (sn.readVReg128 3#5) := by
      rw [n0, n1, n2, n3]; exact hclsM
    have hvn : VregsEq commonConstVregs s sn :=
      (mv.mono (by decide)).trans (nv.mono (by decide))
    have hdefN : Utf8DeferredInv (bs ++ List.ofFn bytes)
        (sn.readVReg128 12#5) (sn.readVReg128 13#5) (sn.readVReg128 30#5) := by
      rw [nv 12#5 (by decide), nv 13#5 (by decide), nv 30#5 (by decide)]
      exact hdefM
    have hx26n : sn.readReg64 .x26 = s.readReg64 .x26 := hgn .x26 (by simp [allLiveGprs])
    have hsw := utf8_switch_to_bs_exec base sn ((bmapAddr ↦₆₄ bmOld) ∗ P)
      spv bmap extra bsStart hpcn hrunn hspn halign
    rw [hx26n] at hsw
    refine SepWP.mono (SepWP.weaken_pre (Entails.of_eq (by ac_rfl)) hsw) ?_
    intro sf Pf _ _ ⟨⟨fx24, fx26, fx19, fv14, fv15, fv29, fv30, fv11, f0, f1, f2, f3, f12, f13,
      fsp, fg, fv⟩, hentf⟩
    have hclsF : ClsVecsNobs bytes (sf.readVReg128 0#5) (sf.readVReg128 1#5)
        (sf.readVReg128 2#5) (sf.readVReg128 3#5) := by
      rw [f0, f1, f2, f3]; exact hclsN
    have hgf : GprsEq utf8NobsKeptGprs s sf := (hgn.mono hsubN).trans fg
    have hvf : VregsEq commonConstVregs s sf := hvn.trans fv
    have hcsf : CommonConsts lutBase sf := hc.of_frame (hgf.mono commonConstGprs_sub_nobs) hvf
    have hinvF : Utf8Inv (bs ++ List.ofFn bytes)
        (sf.readVReg128 12#5) (sf.readVReg128 13#5) (sf.readReg64 .x24) := by
      rw [f12, f13, fx24]
      exact utf8Inv_of_deferred hdefN
    have hx24 : sf.readReg64 .x24 = 0#64 ∨ sf.readReg64 .x24 &&& 0x8000#64 = 0x8000#64 := by
      rw [fx24]
      unfold materializeIncomplete
      split
      · right
        generalize laneN (sn.readVReg128 30#5) 15 = a
        bv_decide
      · left; rfl
    exact ⟨⟨hclsF, hcsf, fsp.trans (nsp.trans msp), hgf,
      hinvF, fv11, fv29, fv30, by rw [fv14, hx26], by rw [fv15, hx26], fx26, fx19, hx24⟩,
      Entails.trans hentf (Entails.of_eq (by ac_rfl))⟩

end SimdJson.Proofs.Utf8Asm
