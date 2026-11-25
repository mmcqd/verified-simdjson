import SimdJson.Exe.FileContents.Glue

/-! Stage 2's table block is at file offset `0xb000`. -/

namespace SimdJson.Exe.FileContents
open SimdJson.Format


theorem fc_tables_formula : Stage2Tables.tableBytes.map UInt8.toBitVec =
    (List.range Stage2Tables.size).map (fun i => (UInt8.ofNat (Stage2Tables.byteAt i)).toBitVec) := by
  simp [Stage2Tables.tableBytes, List.map_map, Function.comp_def]

theorem fc_tables_0 : fc_prefixb ((elf.drop 0xb000).drop (2048 * 0))
    (((Stage2Tables.tableBytes.map UInt8.toBitVec).drop (2048 * 0)).take 2048) = true := by
  rw [fc_elf_drop_split 0xb000 (2048 * 0) 11 0 (by decide), fc_tables_formula, fc_range_chunk]
  decide +kernel

theorem fc_tables_1 : fc_prefixb ((elf.drop 0xb000).drop (2048 * 1))
    (((Stage2Tables.tableBytes.map UInt8.toBitVec).drop (2048 * 1)).take 2048) = true := by
  rw [fc_elf_drop_split 0xb000 (2048 * 1) 11 2048 (by decide), fc_tables_formula, fc_range_chunk]
  decide +kernel

theorem fc_tables_2 : fc_prefixb ((elf.drop 0xb000).drop (2048 * 2))
    (((Stage2Tables.tableBytes.map UInt8.toBitVec).drop (2048 * 2)).take 2048) = true := by
  rw [fc_elf_drop_split 0xb000 (2048 * 2) 12 0 (by decide), fc_tables_formula, fc_range_chunk]
  decide +kernel

theorem fc_tables_3 : fc_prefixb ((elf.drop 0xb000).drop (2048 * 3))
    (((Stage2Tables.tableBytes.map UInt8.toBitVec).drop (2048 * 3)).take 2048) = true := by
  rw [fc_elf_drop_split 0xb000 (2048 * 3) 12 2048 (by decide), fc_tables_formula, fc_range_chunk]
  decide +kernel

theorem fc_tables_4 : fc_prefixb ((elf.drop 0xb000).drop (2048 * 4))
    (((Stage2Tables.tableBytes.map UInt8.toBitVec).drop (2048 * 4)).take 2048) = true := by
  rw [fc_elf_drop_split 0xb000 (2048 * 4) 13 0 (by decide), fc_tables_formula, fc_range_chunk]
  decide +kernel

theorem fc_tables_5 : fc_prefixb ((elf.drop 0xb000).drop (2048 * 5))
    (((Stage2Tables.tableBytes.map UInt8.toBitVec).drop (2048 * 5)).take 2048) = true := by
  rw [fc_elf_drop_split 0xb000 (2048 * 5) 13 2048 (by decide), fc_tables_formula, fc_range_chunk]
  decide +kernel

theorem fc_tables_6 : fc_prefixb ((elf.drop 0xb000).drop (2048 * 6))
    (((Stage2Tables.tableBytes.map UInt8.toBitVec).drop (2048 * 6)).take 2048) = true := by
  rw [fc_elf_drop_split 0xb000 (2048 * 6) 14 0 (by decide), fc_tables_formula, fc_range_chunk]
  decide +kernel

/-- The whole region, from its 7 chunks. -/
theorem fc_tables : (elf.drop 0xb000).take Stage2Tables.size = Stage2Tables.tableBytes.map UInt8.toBitVec := by
  have h := fc_glue (A := elf.drop 0xb000) (R := Stage2Tables.tableBytes.map UInt8.toBitVec) 2048 7 (by decide)
    (by simp [Stage2Tables.tableBytes, Stage2Tables.size])
    (fun i hi => match i, hi with
      | 0, _ => fc_tables_0
      | 1, _ => fc_tables_1
      | 2, _ => fc_tables_2
      | 3, _ => fc_tables_3
      | 4, _ => fc_tables_4
      | 5, _ => fc_tables_5
      | 6, _ => fc_tables_6
      | _ + 7, hi => absurd hi (by omega))
  have hl : (Stage2Tables.tableBytes.map UInt8.toBitVec).length = Stage2Tables.size := by
    simp [Stage2Tables.tableBytes]
  exact hl ▸ h

end SimdJson.Exe.FileContents
