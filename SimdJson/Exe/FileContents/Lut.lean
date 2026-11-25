import SimdJson.Exe.FileContents.Glue

/-! Stage 1's lookup table is at file offset `0x5000`. -/

namespace SimdJson.Exe.FileContents
open SimdJson.Spec SimdJson.Proofs.FlattenAsm


theorem fc_lut_formula : u32Bytes 6144 stage1LutWord =
    (List.range (4 * 6144)).map (fun i => (stage1LutWord (i / 4)).extractLsb' (8 * (i % 4)) 8) := by
  rfl

theorem fc_lut_0 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 0))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 0)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 0) 5 0 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_1 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 1))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 1)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 1) 5 2048 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_2 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 2))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 2)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 2) 6 0 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_3 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 3))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 3)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 3) 6 2048 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_4 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 4))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 4)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 4) 7 0 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_5 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 5))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 5)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 5) 7 2048 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_6 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 6))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 6)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 6) 8 0 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_7 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 7))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 7)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 7) 8 2048 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_8 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 8))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 8)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 8) 9 0 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_9 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 9))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 9)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 9) 9 2048 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_10 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 10))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 10)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 10) 10 0 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

theorem fc_lut_11 : fc_prefixb ((elf.drop 0x5000).drop (2048 * 11))
    (((u32Bytes 6144 stage1LutWord).drop (2048 * 11)).take 2048) = true := by
  rw [fc_elf_drop_split 0x5000 (2048 * 11) 10 2048 (by decide), fc_lut_formula, fc_range_chunk]
  decide +kernel

/-- The whole region, from its 12 chunks. -/
theorem fc_lut : (elf.drop 0x5000).take (4 * 6144) = u32Bytes 6144 stage1LutWord := by
  have h := fc_glue (A := elf.drop 0x5000) (R := u32Bytes 6144 stage1LutWord) 2048 12 (by decide)
    (by simp [u32Bytes_length])
    (fun i hi => match i, hi with
      | 0, _ => fc_lut_0
      | 1, _ => fc_lut_1
      | 2, _ => fc_lut_2
      | 3, _ => fc_lut_3
      | 4, _ => fc_lut_4
      | 5, _ => fc_lut_5
      | 6, _ => fc_lut_6
      | 7, _ => fc_lut_7
      | 8, _ => fc_lut_8
      | 9, _ => fc_lut_9
      | 10, _ => fc_lut_10
      | 11, _ => fc_lut_11
      | _ + 12, hi => absurd hi (by omega))
  exact (u32Bytes_length 6144 stage1LutWord) ▸ h

end SimdJson.Exe.FileContents
