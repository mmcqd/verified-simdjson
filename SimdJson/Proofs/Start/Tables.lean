import SimdJson.Proofs.Stage2Basic

/-!
# Stage 2 entry: the table words the prologue loads

`ldp q18, q19, [x10]` … `ldr x22, [x10, #224]` with `x10 = tables + 13136`: each 64-bit read of
the table block as a `pack64` of `byteAt`s (no evaluation of `tableBytes`), and the six vector
constants as `tableVec`.
-/

namespace SimdJson.Stage2

open Arm64 ProofLib SimdJson.Format

/-- The table block as the kernel sees it. -/
abbrev st_tb : List (BitVec 8) := Stage2Tables.tableBytes.map UInt8.toBitVec

theorem st_tb_length : st_tb.length = 13392 := by
  simp [st_tb, Stage2Tables.tableBytes, Stage2Tables.size]

theorem st_tb_getD (i : Nat) (hi : i < 13392) :
    st_tb.getD i 0#8 = BitVec.ofNat 8 (Stage2Tables.byteAt i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Stage2Tables.tableBytes, List.getElem?_map,
    List.getElem?_range (by simp [Stage2Tables.size]; omega)]
  simp
  rfl

theorem st_tb_word (off : Nat) (h : off + 8 ≤ 13392) :
    ByteSlice.readLE st_tb off 8 =
      pack64 (BitVec.ofNat 8 (Stage2Tables.byteAt off))
        (BitVec.ofNat 8 (Stage2Tables.byteAt (off + 1)))
        (BitVec.ofNat 8 (Stage2Tables.byteAt (off + 2)))
        (BitVec.ofNat 8 (Stage2Tables.byteAt (off + 3)))
        (BitVec.ofNat 8 (Stage2Tables.byteAt (off + 4)))
        (BitVec.ofNat 8 (Stage2Tables.byteAt (off + 5)))
        (BitVec.ofNat 8 (Stage2Tables.byteAt (off + 6)))
        (BitVec.ofNat 8 (Stage2Tables.byteAt (off + 7))) := by
  rw [← ByteSlice.pack64_eq_readLE_8, st_tb_getD _ (by omega), st_tb_getD _ (by omega),
    st_tb_getD _ (by omega), st_tb_getD _ (by omega), st_tb_getD _ (by omega),
    st_tb_getD _ (by omega), st_tb_getD _ (by omega), st_tb_getD _ (by omega)]

theorem st_tv18 : ByteSlice.readLE st_tb 13144 8 ++ ByteSlice.readLE st_tb 13136 8 =
    tableVec 13136 := by
  rw [st_tb_word _ (by omega), st_tb_word _ (by omega)]; decide
theorem st_tv19 : ByteSlice.readLE st_tb 13160 8 ++ ByteSlice.readLE st_tb 13152 8 =
    tableVec 13152 := by
  rw [st_tb_word _ (by omega), st_tb_word _ (by omega)]; decide
theorem st_tv20 : ByteSlice.readLE st_tb 13176 8 ++ ByteSlice.readLE st_tb 13168 8 =
    tableVec 13168 := by
  rw [st_tb_word _ (by omega), st_tb_word _ (by omega)]; decide
theorem st_tv21 : ByteSlice.readLE st_tb 13192 8 ++ ByteSlice.readLE st_tb 13184 8 =
    tableVec 13184 := by
  rw [st_tb_word _ (by omega), st_tb_word _ (by omega)]; decide
theorem st_tv22 : ByteSlice.readLE st_tb 13208 8 ++ ByteSlice.readLE st_tb 13200 8 =
    tableVec 13200 := by
  rw [st_tb_word _ (by omega), st_tb_word _ (by omega)]; decide
theorem st_tv23 : ByteSlice.readLE st_tb 13224 8 ++ ByteSlice.readLE st_tb 13216 8 =
    tableVec 13216 := by
  rw [st_tb_word _ (by omega), st_tb_word _ (by omega)]; decide
theorem st_tw21 : ByteSlice.readLE st_tb 13296 8 = 100000000#64 := by
  rw [st_tb_word _ (by omega)]; decide
theorem st_tw22 : ByteSlice.readLE st_tb 13360 8 = 10000000000000000#64 := by
  rw [st_tb_word _ (by omega)]; decide

end SimdJson.Stage2
