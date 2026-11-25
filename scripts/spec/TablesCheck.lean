import SimdJson.Format.Stage2Tables
/-!
Test driver for `SimdJson.Format.Stage2Tables.tableBytes`: is it, byte for byte, the block the C
generator `s2_tables(true)` (bench/exp2/s2_tables.h) produces?

  lake env lean --run scripts/spec/TablesCheck.lean DUMPFILE

`DUMPFILE` holds the 13,392 bytes written by `scripts/spec/tables_dump.cpp`.
-/
open SimdJson.Format.Stage2Tables

def main (args : List String) : IO UInt32 := do
  let dump ← IO.FS.readBinFile args.head!
  if dump.size != size then
    IO.println s!"SIZE MISMATCH: dump has {dump.size} bytes, spec has {size}"
    return 1
  let spec := tableBytes.toArray
  let mut bad := 0
  for i in [:size] do
    if spec[i]! != dump.get! i then
      if bad < 20 then IO.println s!"MISMATCH at {i}: spec {spec[i]!} dump {dump.get! i}"
      bad := bad + 1
  IO.println (if bad == 0 then s!"OK: all {size} bytes agree" else s!"{bad} MISMATCHES")
  return (if bad == 0 then 0 else 1)
