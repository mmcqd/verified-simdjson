import SimdJson.Exe.Interface
import SimdJson.Exe.TapeSize.Basic

/-!
# A tape that holds the input's value fits the tape buffer

`TapeSize.tape_size_lt` is `TapeSizeStatement` for inputs shorter than `inputLimit` (2 GiB), the
only inputs the executable parses (`AtParse.size`). The proof (`TapeSize/Basic.lean`):

* a tape that holds `v` has exactly `tlen v + 2` words: the decoder pins the end of every entry
  (`size_of_holds`);
* the model of Stage 2, on such an input, builds the tape `r, encT v, r` of `tlen v + 2` words
  within two words per index plus the root word (`RootOK` in `Proofs/ModelCorrect/Root.lean`).

The model-correctness proof needs the input to be shorter than `2^31` bytes (it fails, for
example, on a string of `2^32` bytes or more, which `toDom` accepts), which is why
`TapeSizeStatement` has that hypothesis.
-/

namespace SimdJson.Exe.TapeSize

open SimdJson.Spec SimdJson.Format

/-- **The tape bound**, for inputs the executable parses (shorter than `inputLimit`). -/
theorem tape_size_lt : ∀ (input : ByteArray) (t : TapeImage) (v : DomValue),
    input.size < inputLimit →
    (parseJson input).bind toDom = some v → t.Holds v →
    t.words.size ≤ 2 * (Stage1.referenceIndices input).size + 2 :=
  fun input t v hsize hv ht => tape_size_of_lt input t v hsize hv ht

end SimdJson.Exe.TapeSize

namespace SimdJson.Exe

/-- **The tape fits.** -/
theorem tape_size : TapeSizeStatement := TapeSize.tape_size_lt

end SimdJson.Exe
