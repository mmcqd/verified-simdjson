import SimdJson.Exe.FileContents.Code
import SimdJson.Exe.FileContents.Lut
import SimdJson.Exe.FileContents.Tables

/-!
# The file holds the code and the tables

`FileContentsStatement`, by computation: each of the three regions is compared with what it
should hold 2,048 bytes at a time (`decide +kernel` on `fc_prefixb`, one theorem per chunk, in
`FileContents/Code.lean`, `Lut.lean`, `Tables.lean`), and `fc_glue` assembles the chunks.
A single comparison of a whole region is too deep for the kernel. To keep each chunk cheap,
neither side is walked from its start: the file side skips whole 4,096-byte chunks of `elf`
(`fc_elf_drop_split`, `FileContents/Elf.lean`), and a table side defined by a formula is
rewritten to the formula on the chunk's indices only (`fc_range_chunk`).
-/

namespace SimdJson.Exe

/-- **The file holds the code and the tables.** -/
theorem file_contents : FileContentsStatement :=
  ⟨FileContents.fc_code, FileContents.fc_lut, FileContents.fc_tables⟩

end SimdJson.Exe
