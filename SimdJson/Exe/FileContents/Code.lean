import SimdJson.Exe.FileContents.Glue

/-! The code is at file offset `0x1000`. -/

namespace SimdJson.Exe.FileContents
open SimdJson.Generated


theorem fc_exeCodeWords_length : exeCodeWords.length = 3902 := by
  have h1 : exeDriverWords.length = 104 := by decide +kernel
  have h2 : stage1Words.length = 1230 := by decide +kernel
  have h3 : exeGapWords.length = 2 := by decide +kernel
  have h4 : stage2Words.length = 2540 := by decide +kernel
  have h5 : exeTailWords.length = 26 := by decide +kernel
  simp only [exeCodeWords, List.length_append, h1, h2, h3, h4, h5]

theorem fc_code_0 : fc_prefixb ((elf.drop 0x1000).drop (2048 * 0))
    (((exeCodeWords.flatMap Arm64.Program.wordToBytesLE).drop (2048 * 0)).take 2048) = true := by
  rw [fc_elf_drop_split 0x1000 (2048 * 0) 1 0 (by decide)]
  decide +kernel

theorem fc_code_1 : fc_prefixb ((elf.drop 0x1000).drop (2048 * 1))
    (((exeCodeWords.flatMap Arm64.Program.wordToBytesLE).drop (2048 * 1)).take 2048) = true := by
  rw [fc_elf_drop_split 0x1000 (2048 * 1) 1 2048 (by decide)]
  decide +kernel

theorem fc_code_2 : fc_prefixb ((elf.drop 0x1000).drop (2048 * 2))
    (((exeCodeWords.flatMap Arm64.Program.wordToBytesLE).drop (2048 * 2)).take 2048) = true := by
  rw [fc_elf_drop_split 0x1000 (2048 * 2) 2 0 (by decide)]
  decide +kernel

theorem fc_code_3 : fc_prefixb ((elf.drop 0x1000).drop (2048 * 3))
    (((exeCodeWords.flatMap Arm64.Program.wordToBytesLE).drop (2048 * 3)).take 2048) = true := by
  rw [fc_elf_drop_split 0x1000 (2048 * 3) 2 2048 (by decide)]
  decide +kernel

theorem fc_code_4 : fc_prefixb ((elf.drop 0x1000).drop (2048 * 4))
    (((exeCodeWords.flatMap Arm64.Program.wordToBytesLE).drop (2048 * 4)).take 2048) = true := by
  rw [fc_elf_drop_split 0x1000 (2048 * 4) 3 0 (by decide)]
  decide +kernel

theorem fc_code_5 : fc_prefixb ((elf.drop 0x1000).drop (2048 * 5))
    (((exeCodeWords.flatMap Arm64.Program.wordToBytesLE).drop (2048 * 5)).take 2048) = true := by
  rw [fc_elf_drop_split 0x1000 (2048 * 5) 3 2048 (by decide)]
  decide +kernel

theorem fc_code_6 : fc_prefixb ((elf.drop 0x1000).drop (2048 * 6))
    (((exeCodeWords.flatMap Arm64.Program.wordToBytesLE).drop (2048 * 6)).take 2048) = true := by
  rw [fc_elf_drop_split 0x1000 (2048 * 6) 4 0 (by decide)]
  decide +kernel

theorem fc_code_7 : fc_prefixb ((elf.drop 0x1000).drop (2048 * 7))
    (((exeCodeWords.flatMap Arm64.Program.wordToBytesLE).drop (2048 * 7)).take 2048) = true := by
  rw [fc_elf_drop_split 0x1000 (2048 * 7) 4 2048 (by decide)]
  decide +kernel

/-- The whole region, from its 8 chunks. -/
theorem fc_code : (elf.drop 0x1000).take (4 * exeCodeWords.length) = exeCodeWords.flatMap Arm64.Program.wordToBytesLE := by
  have h := fc_glue (A := elf.drop 0x1000) (R := exeCodeWords.flatMap Arm64.Program.wordToBytesLE) 2048 8 (by decide)
    (by rw [fc_flatMap_wordToBytesLE_length, fc_exeCodeWords_length]; decide)
    (fun i hi => match i, hi with
      | 0, _ => fc_code_0
      | 1, _ => fc_code_1
      | 2, _ => fc_code_2
      | 3, _ => fc_code_3
      | 4, _ => fc_code_4
      | 5, _ => fc_code_5
      | 6, _ => fc_code_6
      | 7, _ => fc_code_7
      | _ + 8, hi => absurd hi (by omega))
  exact (fc_flatMap_wordToBytesLE_length exeCodeWords) ▸ h

end SimdJson.Exe.FileContents
