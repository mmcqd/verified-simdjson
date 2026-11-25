import SimdJson.Proofs.NumGeneric.Main

/-!
# Stage 2: `.Lnum_generic` meets its contract

`generic_routine`: `.Lnum_generic` (`GenericRoutineStatement`), given the contracts of the two
routines it tail-calls. Proof in `NumGeneric/`:
* `Basic`, `Steps`: the keeps relations (`NgK`, `NgKeeps`), `Inv` through code that writes
  `v4` (`ng_inv_keep8`, `ng_inv_push8`), the six save slots in `Data.low` (`ng_lowWith`,
  `ng_live_cells`), the flag word `ngFl`;
* `Frame`: prologue and the four restoring epilogues;
* `IntLoop`, `FracLoop`, `ExpLoop`: the three digit loops compute `genInt`, `genFrac`,
  `expDigits` (induction on the fuel);
* `Glue1`–`Glue3`, `Checks`, `Endings`: the straight-line code between them, at the code level;
* `ExpPart`, `Scan`: the code computes `genExpPart` and `genScan`;
* `Paths`: the exits (`.Lng_fail`, push then `ret`, the two tail branches) meet the contract;
* `Main`: the assembly.
-/

namespace SimdJson.Stage2

/-- **`.Lnum_generic` meets its contract.** -/
theorem generic_routine (hEl : ElRoutineStatement) (hFb : FallbackRoutineStatement) :
    GenericRoutineStatement :=
  ng_generic_proof hEl hFb

end SimdJson.Stage2
