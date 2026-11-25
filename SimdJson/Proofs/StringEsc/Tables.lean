import SimdJson.Spec.Json
import SimdJson.Format.Stage2Tables
import ProofLib.SepLogic.SliceArray
import Std.Tactic.BVDecide

/-!
# The escape loop: tables, `HEX4` and the UTF-8 stores

Pure facts used by the escape path of `.Lstring_slow`:

* the escape table (`ldrb` at `tables + 512 + ch`) is `escapeMap`, the hex table (`tables + 768`)
  is `hexValue`;
* `HEX4` (four table lookups, `orr`s, `tbnz #7`, then `(h0 << 4 | h1) << 8 | h2 << 4 | h3`)
  computes `hex4`, with bit 7 set exactly when `hex4` is `none` (`hex4_machine`);
* the 1/2/3/4-byte stores of `.Lu_utf8_1or2`, the 3-byte case and `.Lu_surrogate` write
  `utf8Encode` of the code point (`utf8_1` … `utf8_4`; the 3-byte case stores 4 bytes, the last
  one is scratch); `surrogate_cp` is the code-point arithmetic of a surrogate pair.
-/

namespace SimdJson.Stage2.StringEsc

open SimdJson.Spec SimdJson.Format SimdJson.Format.Stage2Tables ProofLib
open ProofLib.ByteSlice (unpackLE)

theorem byteAt_esc (ch : Nat) (h : ch < 256) : byteAt (512 + ch) = escapeMap ch := by
  unfold byteAt
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem byteAt_hex (ch : Nat) (h : ch < 256) : byteAt (768 + ch) = hexValue ch := by
  unfold byteAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left]

theorem hexValue_cases (n : Nat) : hexValue n < 16 ∨ hexValue n = 0xff := by
  unfold hexValue
  split
  · left; omega
  · split
    · left; omega
    · split
      · left; omega
      · right; rfl

theorem hexDigit_nat : ∀ n, n < 256 →
    hexDigit (UInt8.ofNat n) = if hexValue n = 0xff then none else some (hexValue n) := by
  decide +kernel

theorem hexDigit_eq (x : UInt8) :
    hexDigit x = if hexValue x.toNat = 0xff then none else some (hexValue x.toNat) := by
  have h := hexDigit_nat x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

/-- The four table values as the code holds them (zero-extended `ldrb`). -/
abbrev hv (x : UInt8) : BitVec 32 := BitVec.ofNat 32 (hexValue x.toNat)

theorem hex_combine (x y z w : BitVec 32) (hx : x < 16#32) (hy : y < 16#32) (hz : z < 16#32)
    (hw : w < 16#32) :
    ((w ||| z <<< 4) ||| (y ||| x <<< 4) <<< 8) = ((x * 16#32 + y) * 16#32 + z) * 16#32 + w ∧
    (x ||| y ||| z ||| w).getLsbD 7 = false := by
  constructor <;> bv_decide

theorem hv_lt (x : UInt8) (h : hexValue x.toNat < 16) : hv x < 16#32 := by
  rw [BitVec.lt_def]; simp [hv]; omega

theorem hv_bad (x : UInt8) (h : hexValue x.toNat = 0xff) : (hv x).getLsbD 7 = true := by
  simp [hv, h]

theorem hex4_good (a b c d : UInt8) (ha : hexValue a.toNat < 16) (hb : hexValue b.toNat < 16)
    (hc : hexValue c.toNat < 16) (hd : hexValue d.toNat < 16) :
    hex4 a b c d = some (((hexValue a.toNat * 16 + hexValue b.toNat) * 16 + hexValue c.toNat) * 16
      + hexValue d.toNat) := by
  simp only [hex4, hexDigit_eq, if_neg (show hexValue a.toNat ≠ 0xff by omega),
    if_neg (show hexValue b.toNat ≠ 0xff by omega), if_neg (show hexValue c.toNat ≠ 0xff by omega),
    if_neg (show hexValue d.toNat ≠ 0xff by omega)]
  rfl

theorem hex4_bad (a b c d : UInt8)
    (h : hexValue a.toNat = 0xff ∨ hexValue b.toNat = 0xff ∨ hexValue c.toNat = 0xff ∨
      hexValue d.toNat = 0xff) : hex4 a b c d = none := by
  rcases h with h | h | h | h <;>
  simp [hex4, hexDigit_eq, h] <;> split <;> simp <;> split <;> simp <;> split <;> simp

/-- **`HEX4`**: bit 7 of the `orr` of the four table values is set iff `hex4` fails; otherwise
    the combined value is `hex4`'s. -/
theorem hex4_machine (a b c d : UInt8) :
    ((hv a ||| hv b ||| hv c ||| hv d).getLsbD 7 = true → hex4 a b c d = none) ∧
    ((hv a ||| hv b ||| hv c ||| hv d).getLsbD 7 = false →
      hex4 a b c d = some ((hv d ||| hv c <<< 4) ||| (hv b ||| hv a <<< 4) <<< 8).toNat) := by
  by_cases hall : hexValue a.toNat < 16 ∧ hexValue b.toNat < 16 ∧ hexValue c.toNat < 16 ∧
      hexValue d.toNat < 16
  · obtain ⟨ha, hb, hc, hd⟩ := hall
    obtain ⟨h1, h2⟩ := hex_combine (hv a) (hv b) (hv c) (hv d) (hv_lt a ha) (hv_lt b hb)
      (hv_lt c hc) (hv_lt d hd)
    refine ⟨fun h => absurd h (by rw [h2]; decide), fun _ => ?_⟩
    rw [h1, hex4_good a b c d ha hb hc hd]
    congr 1
    simp only [BitVec.toNat_add, BitVec.toNat_mul, hv, BitVec.toNat_ofNat]
    omega
  · have hbad : hexValue a.toNat = 0xff ∨ hexValue b.toNat = 0xff ∨ hexValue c.toNat = 0xff ∨
        hexValue d.toNat = 0xff := by
      rcases hexValue_cases a.toNat with ha | ha <;>
      rcases hexValue_cases b.toNat with hb | hb <;>
      rcases hexValue_cases c.toNat with hc | hc <;>
      rcases hexValue_cases d.toNat with hd | hd <;> first | omega | (exfalso; exact hall ⟨ha, hb, hc, hd⟩)
    have h7 : (hv a ||| hv b ||| hv c ||| hv d).getLsbD 7 = true := by
      rcases hbad with h | h | h | h <;> simp [BitVec.getLsbD_or, hv_bad _ h]
    exact ⟨fun _ => hex4_bad a b c d hbad, fun h => absurd h (by rw [h7]; decide)⟩

/-! ## UTF-8 -/

theorem ofNat8_hi (cp : BitVec 32) (s : Nat) (hs : s < 32) :
    BitVec.ofNat 8 (cp.toNat / 2 ^ s) = (cp >>> s).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ofNat8_mid (cp : BitVec 32) (s : Nat) (hs : s < 32) :
    BitVec.ofNat 8 (cp.toNat / 2 ^ s % 64) = ((cp >>> s) &&& 0x3f#32).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.and_two_pow_sub_one_eq_mod (cp.toNat / 2 ^ s) 6
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 32 = 2 ^ 6 - 1 from rfl, h]

theorem toBitVec_toUInt8 (n : Nat) : n.toUInt8.toBitVec = BitVec.ofNat 8 n := by
  simp [Nat.toUInt8, UInt8.ofNat]

/-- `strb w9`: one byte. -/
theorem utf8_1 (cp : BitVec 32) (h : cp.toNat < 0x80) :
    (utf8Encode cp.toNat).map UInt8.toBitVec = [cp.setWidth 8] := by
  rw [utf8Encode, if_pos h]
  simp only [List.map_cons, List.map_nil, toBitVec_toUInt8, List.cons.injEq, and_true]
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

/-- `strh w10` of `.Lu_utf8_1or2`'s second case: two bytes. -/
theorem utf8_2 (cp : BitVec 32) (h1 : 0x80 ≤ cp.toNat) (h2 : cp.toNat < 0x800) :
    (utf8Encode cp.toNat).map UInt8.toBitVec =
      unpackLE 2 (((cp >>> 6) ||| 0xc0#32) ||| ((cp &&& 0x3f#32) ||| 0x80#32) <<< 8) := by
  rw [utf8Encode, if_neg (by omega), if_pos h2]
  simp only [List.map_cons, List.map_nil, toBitVec_toUInt8, unpackLE, List.range_succ,
    List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append]
  rw [BitVec.ofNat_add, BitVec.ofNat_add, show cp.toNat / 0x40 = cp.toNat / 2 ^ 6 by rfl,
    ofNat8_hi cp 6 (by omega), show cp.toNat % 0x40 = cp.toNat / 2 ^ 0 % 64 by simp,
    ofNat8_mid cp 0 (by omega)]
  have hb : cp < 0x800#32 := by rw [BitVec.lt_def]; simpa using h2
  simp only [List.cons.injEq, and_true]
  constructor <;> bv_decide

/-- `str w10` of the 3-byte case: four bytes, of which the first three are the encoding. -/
theorem utf8_3 (cp : BitVec 32) (h1 : 0x800 ≤ cp.toNat) (h2 : cp.toNat < 0x10000) :
    (utf8Encode cp.toNat).map UInt8.toBitVec =
      (unpackLE 4 ((((cp >>> 12) ||| 0xe0#32) |||
          ((((cp >>> 6) &&& 0x3f#32) ||| 0x80#32) <<< 8)) |||
        (((cp &&& 0x3f#32) ||| 0x80#32) <<< 16))).take 3 := by
  rw [utf8Encode, if_neg (by omega), if_neg (by omega), if_pos h2]
  simp only [List.map_cons, List.map_nil, toBitVec_toUInt8, unpackLE, List.range_succ,
    List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    List.map_append, List.take_succ_cons, List.take_zero]
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add,
    show cp.toNat / 0x1000 = cp.toNat / 2 ^ 12 by rfl, ofNat8_hi cp 12 (by omega),
    show cp.toNat / 0x40 % 0x40 = cp.toNat / 2 ^ 6 % 64 by rfl, ofNat8_mid cp 6 (by omega),
    show cp.toNat % 0x40 = cp.toNat / 2 ^ 0 % 64 by simp, ofNat8_mid cp 0 (by omega)]
  have hb : cp < 0x10000#32 := by rw [BitVec.lt_def]; simpa using h2
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-- `str w10, [x14], #4` of `.Lu_surrogate`: four bytes. -/
theorem utf8_4 (cp : BitVec 32) (h1 : 0x10000 ≤ cp.toNat) (h2 : cp.toNat < 0x110000) :
    (utf8Encode cp.toNat).map UInt8.toBitVec =
      unpackLE 4 ((((cp >>> 18) ||| 0xf0#32) |||
          ((((cp >>> 12) &&& 0x3f#32) ||| 0x80#32) <<< 8)) |||
        (((((cp >>> 6) &&& 0x3f#32) ||| 0x80#32) |||
          (((cp &&& 0x3f#32) ||| 0x80#32) <<< 8)) <<< 16)) := by
  rw [utf8Encode, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  simp only [List.map_cons, List.map_nil, toBitVec_toUInt8, unpackLE, List.range_succ,
    List.range_zero, List.nil_append, List.map_cons, List.map_nil, List.cons_append,
    List.map_append]
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_add,
    show cp.toNat / 0x40000 = cp.toNat / 2 ^ 18 by rfl, ofNat8_hi cp 18 (by omega),
    show cp.toNat / 0x1000 % 0x40 = cp.toNat / 2 ^ 12 % 64 by rfl, ofNat8_mid cp 12 (by omega),
    show cp.toNat / 0x40 % 0x40 = cp.toNat / 2 ^ 6 % 64 by rfl, ofNat8_mid cp 6 (by omega),
    show cp.toNat % 0x40 = cp.toNat / 2 ^ 0 % 64 by simp, ofNat8_mid cp 0 (by omega)]
  have hb : cp < 0x110000#32 := by rw [BitVec.lt_def]; simpa using h2
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- The code point of a surrogate pair, as `.Lu_surrogate` computes it
    (`w10 = hi - 0xd800`, `s2 = w10 << 10`, `w9 = lo - 0xdc00 + s2 + 0x10000`). -/
theorem surrogate_cp (hi lo : BitVec 32) (h1 : 0xD800 ≤ hi.toNat) (h2 : hi.toNat < 0xDC00)
    (h3 : 0xDC00 ≤ lo.toNat) (h4 : lo.toNat < 0xE000) :
    ((lo - 0xdc00#32) + ((hi - 0xd800#32) <<< 10) + 0x10000#32).toNat =
      0x10000 + (hi.toNat - 0xD800) * 0x400 + (lo.toNat - 0xDC00) := by
  bv_omega

end SimdJson.Stage2.StringEsc
