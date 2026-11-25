# Bugs found by trying to verify

A running record of defects in the kernels (and in code around them) that were found because of
the verification effort: by writing a specification and testing the kernel against it, by pinning
down a theorem's preconditions, or by a proof that would not go through. Each entry says what was
wrong, how it showed up, and what was done. Newest first.

Bugs found by ordinary testing during optimisation are listed separately at the end.

## Stage 2 (`asm/stage2.S`)

### S2-2. Out-of-bounds reads and writes on a truncated document with JSON-looking padding

- **Found** 2026-11-25, while fixing the memory contract of the Stage 2 theorem
  (`SimdJson/Proofs/Stage2Statement.lean`) and working out what a refinement proof would need to
  know about index reads past the last real index.
- **What was wrong.** The 8 sentinel index entries after Stage 1's indices held `len`, so every
  index read past the end landed on the first padding byte. The ABI lets the 64 padding bytes
  hold anything. The array/object openers and the slow string path check for "past the limit";
  the number and literal handlers do not. With the document `[` and padding
  `true,true,true,…` (also `1,1,…`, `null,…`, `-1,…`, `1.5,…`, `9,…`) the kernel accepted the
  padding as further array elements, consumed two sentinels per element, ran past the 8
  sentinels and past the tape, and read and wrote out of bounds.
- **How it showed up.** Reasoning about the invariant predicted it; `scripts/spec/guard_check.cpp`
  (every region placed against `PROT_NONE` guard pages at exactly the contract's size) then
  faulted on it. The earlier guard runs had passed because they padded with one repeated byte.
- **Why earlier tests missed it.** Every test padded with a single repeated byte (or spaces), and
  a lone `t` or `1` followed by itself is not a value followed by a comma.
- **Fix** (commit `749c50e`). The sentinels now hold `idx[0]`. A container is only entered when
  that byte is `[` or `{`, so a read past the limit yields an opener, which the existing checks
  reject. No instruction was added to any loop; interleaved A/B over 16 files: +0.1% (noise).
- **Regression test.** `guard_check LISTFILE prefixes`: every prefix of every input under 38
  padding patterns; 6.8 million guarded runs without a fault.

### S2-1. Exponents of 19 or more digits: accumulator wraps, `1e1000000000000000000000` accepted as `+0.0`

- **Found** 2026-11-25, by the first run of the kernel against the statement of the Stage 2
  theorem (`scripts/spec/check_json_spec.py tape stage2 numfuzz`), which compares the kernel's
  tape with `(parseJson input).bind toDom`.
- **What was wrong.** When the kernel was promoted, the table of powers of ten as integers moved
  from `tables[1024..)` to `tables[13232..)` (to make room for powers of ten as doubles, which
  removed an instruction the ISA model could not decode). Two loads of the exponent clamp
  `10^15` kept the old offset and read the bit pattern of `double(10^15)` instead (about
  `4.8e18` as an integer). The exponent accumulator could then exceed 64 bits and wrap.
- **Effect.** Documents containing a number whose exponent has 19 or more significant digits
  could be accepted with the wrong value (36 of 6,000 number-fuzz cases; e.g.
  `1e1000000000000000000000` → `+0.0`, where the correct result is rejection as infinite).
- **Why earlier tests missed it.** `domtest` (83 cases) and `domcheck` (30,000 fuzz documents,
  bit-for-bit against `simdjson::dom`) contain no exponent that long.
- **Fix** (commit `076ced7`). Both loads read `pow10_u64[15]`.
- **Regression test.** The number-focused fuzz generator includes huge exponents; 15,000 cases
  over three seeds now agree, and the Lean number rule agrees with Python's `float()` on all.

## Stage 1 (`asm/stage1.S`)

### S1-1. Inputs of 2 GiB or more are not safe (documented limit was 4 GiB)

- **Found** 2026-11-25, while porting the Stage 1 proof to the promoted kernel: the lemmas about
  Mode 2's bitmap address (`mode2_x26_asr3_add32` and friends in `Stage1Final.lean`) are only
  true below `2^31`.
- **What is wrong.** In Mode 2 the kernel keeps the block offset `64 n - 256` in a 32-bit
  register, sign-extends it (`sxtw`) and derives the address of the block's bitmap word from it
  (`add x9, x9, x26, asr #3`). From offset `2^31 + 256` on the sign extension is negative and the
  bitmap store goes to the wrong address. The header still promised `len < 2^32`.
- **Resolution.** Not fixed in the kernel: the precondition is now `len < 2^31`, in the theorem
  (`Call.WellFormed.size_lt_2GiB`) and in `include/verified_simdjson.h`. Lifting the limit would
  need 64-bit offset arithmetic in Mode 2.

## Around the kernels

### A-7. The Stage 2 statement does not say the returned word count fits the tape buffer

- **Found** 2026-11-25, while writing the contract of the executable's code that writes the tape
  to standard output (`SimdJson/Exe/Interface.lean`).
- **What is missing (in the statement, not the kernel).** `Stage2Correct` says the function
  returns a number `n` and that "the first `n` words of the tape buffer" hold the value. The
  buffer's contents are modelled as a function on all of `Nat`, so nothing in the statement
  excludes `n` larger than the buffer's capacity; a caller that goes on to read `n` words cannot
  conclude from the theorem that they are inside the memory it owns. The kernel never writes
  past `2 · indices + 2` words (its invariant says so), so this is a gap in what is stated.
- **Resolution.** Not by changing the kernel's theorem: `SimdJson.Exe.tape_size`
  (`Exe/TapeSize.lean`) proves, as a pure fact, that any tape holding the value of an input
  shorter than 2 GiB has at most `2 · indices + 2` words, which is the capacity the caller must
  provide: the number of words is determined by the value, and the Stage 2 model's tape is that
  small. The executable's proof uses it. (For longer inputs the bound is not proved; the model
  has the 2 GiB limit too.)

### A-6. The Stage 2 statement allowed an input within 128 bytes of the top of the address space

- **Found** 2026-11-25, by the machine-code proof of `.Lstring_slow`'s escape loop, which could
  not get past `add x15, x0, x8` at `.Lu_seg`.
- **What was wrong (in the statement, not the kernel).** When the bitmap words of the input hold
  no further backslash, `.Lu_find_from` may take the word *after* the last block's — which the
  contract leaves arbitrary — and, if it is non-zero, set the backslash cursor to
  `64 · blocks + ctz(word)`, up to 126 bytes past the input's end. That is harmless as a value
  ("no backslash left" is any cursor at or past the end), and it is never dereferenced; but the
  code then forms `buf + cursor` and compares. The statement only excluded wrap-around for
  `buf + len + 64`, so for an input ending within 127 bytes of `2^64` the sum could wrap and
  the kernel would treat a string's tail as an escape. No real address is that high.
- **Fix.** `Call.WellFormed.input_no_wrap` is now `buf + len + 128 < 2^64` (and the same in
  `PipelineStatement`). Every finished Stage 2 proof was rebuilt against it unchanged.
- **Alternatives not taken.** Require the extra bitmap word to be zero (Stage 1's contract does
  not promise it), or clamp the cursor in the kernel (an instruction on the lookup path, and it
  would shift every code offset under the existing proofs).

### A-5. The Stage 1 theorem requires the input to be in writable memory (open)

- **Found** 2026-11-25, writing the statement that joins the two kernels
  (`SimdJson/Proofs/PipelineStatement.lean`).
- **What is wrong (in the statement, not the kernel).** `stage1_correct` takes the input as
  `bytesAt buf …`, the logic's *read-write* points-to, although Stage 1 only reads it. The
  theorem therefore says nothing about an input mapped read-only (a `PROT_READ` `mmap` of a
  file). Stage 2's statement takes the input read-only, as it should. Nothing false is claimed;
  the Stage 1 theorem is narrower than the kernel deserves.
- **Status.** Open. The pipeline statement inherits the restriction (it converts the input to
  read-only for Stage 2). Lifting it means restating the Stage 1 load lemmas for read-only
  memory.

### A-4. The Stage 2 theorem statement allowed the index array and the input to wrap past 2^64

- **Found** 2026-11-25, by the first machine-code proofs against the Stage 2 interface
  (`SimdJson/Proofs/Stage2Basic.lean`): the handlers could not be proved as stated.
- **What was wrong (in the statement, not the kernel).** The kernel compares its index cursor
  with the index limit, and input positions with the end of the input, as unsigned numbers
  (`cmp x2, x3; b.hi .Lfail`, …). The separation-logic model permits a memory region that wraps
  around the end of the address space, and `Stage2CorrectStatement` did not exclude it. For such
  a (physically impossible) layout the statement was false: the kernel would return `-1` on valid
  JSON, or read past the sentinels.
- **Fix.** `Call.WellFormed` gained `input_no_wrap` and `idx_no_wrap`, as the Stage 1 theorem
  already had for its input. The same proof attempt found that the invariant `Inv` omitted the
  stack alignment the ISA model demands for `sp`-relative accesses; added.

### A-3. `JsonNumber` could not tell `10` from `10e0` (specification gap)

- **Found** 2026-11-25, writing `toDom`: `simdjson::dom` and the kernel store `10` as an integer
  and `10e0`, `1.0e1`, `10.0` as doubles, but the reference spec kept only the value
  `mantissa · 10^exponent`, in which the two are the same number. Any statement relating
  `parseJson` to the tape would have been false on such inputs.
- **Fix** (commit `fbe6e45`). `JsonNumber.integral` records "written with neither fraction nor
  exponent".

### A-2. `simdjson_stage1` wrapper called the five-argument kernel with four arguments

- **Found** 2026-11-25, auditing the ABI for the new Stage 1 theorem (the fifth argument `extra`
  appears in `AtEntry`). The C convenience wrapper in `asm/stage1_lut.c` and the prototype in
  the header still had four parameters, so the kernel read a garbage `extra` pointer and wrote
  the backslash bitmap through it.
- **Fix** (commit `dc5609b`). Header and wrapper follow the five-argument ABI.

### A-1. Lab harness added closing quotes that Stage 1 already emits

- **Found** 2026-11-25, running the kernel against the tape-format spec: `s2lab dump` and
  `s2lab check` reported a Stage 1 mismatch on every input containing a string, because
  `prepare()` in `bench/exp2/s2_main.cpp` still appended closing-quote indices by hand.
- **Fix** (commit `076ced7`).

## Checked and found correct (no change made)

Places where a proof had to look hard and the kernel turned out right; recorded so nobody
"fixes" them.

- **N-1. Eisel–Lemire for negative exponents** (2026-11-25, `SimdJson/Proofs/Float/`). The
  tabulated reciprocal power of five is rounded *up*, so the exact product can lie just below
  the computed `hi:lo`; the kernel never tests for that. When the product lands exactly on an
  even 54-bit value with `lo = 0`, the true truncation is one less (and at `2^53` the binade
  drops), yet the rounding still comes out right. The published Eisel–Lemire argument does not
  cover this case; the proof here does.
- **N-2. Two float checks are stricter than necessary** (same proof): the tie tests use
  `lo ≤ 1` where `lo = 0` would do, and the inline path's midpoint test ignores bit 0 of `hi`
  when the product has 128 bits. Both only send a few more numbers to the slower routine;
  neither affects a result.
- **S-1. The escape loop reads past the closing quote's position without comparing**
  (2026-11-25, `SimdJson/Model/Stage2String.lean`): the escaped character and the hex digits of
  `\uXXXX` are read before any bounds check. Safe because Stage 1 never indexes an escaped
  quote, so the byte before a closing quote is never an unpaired backslash, and any other byte
  read at or past the end is not a valid escape or hex digit. Stated as
  `SlowStringCorrectStatement` (tested on 71,000 cases; proved as `slow_string_correct`).

- **S-2. The escape loop's bitmap lookups rely on the cursor staying inside the string**
  (2026-11-25, found by the machine-code proof of `.Lstring_slow`, which could not step past
  `ldp x15, x2, [x15]` in `.Lu_find_from`). Each "next backslash" lookup reads the bitmap word
  of the cursor's block and the one after it; the bitmap has one word per block plus one. If the
  cursor could pass the closing quote — as the code's structure allows after a backslash right
  before the quote or a `\uXXXX` straddling it — a string ending in the input's last block could
  read a word beyond the bitmap. On Stage 1's output the cursor never passes the quote before a
  lookup (same reason as S-1). Not a kernel change: stated as `SlowStringBoundedStatement`
  (`SimdJson/Model/Stage2StringBound.lean`; tested on 85,000 cases, tight; proved as
  `slow_string_bounded`) and
  added as a hypothesis of the routine's proof. The contract of `.Lstring_slow` had been
  written without it.

## Earlier, in the Stage 2 prototypes (before the kernel was promoted)

Recorded from the session history of 2026-11-23; these were fixed in the prototypes of the time
(`bench/exp2/cand_c3.cpp`, `cand_c4.cpp`, `asm/exp2/k2.S`), before any commit, so there are no
commit references.

- **P-2. `k2`: wrong digit count in the number path** (a shift by the wrong amount), found by
  the Lean spec check (`check_json_spec.py kernel`); after the fix `k2` agreed with the spec on
  the conformance suite and 500,000 fuzz inputs.
- **P-1. `c3` / `c4`: integers of exactly 16 digits, and of 33 or more digits, parsed wrongly**
  in the number fast path; two separate bugs, both found by the first run of the Lean spec check
  against the prototypes.

## Found by testing, not by verification

- **T-1. One-byte document `{` with padding byte `"`** (2026-11-25, found by the string stress
  test `s2lab strtest`): Stage 2 treated the padding as a key and copied about 4 GB. Fixed with a
  bounds check on the slow string path. Same family as S2-2 (trusting what lies past the last
  index), which the stress test did not reach because it varied only the padding *byte*.
