#ifndef VERIFIED_SIMDJSON_H
#define VERIFIED_SIMDJSON_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/** Number of uint32_t entries in the precomputed Stage 1 bitmask LUT (24,576 bytes). */
#define SIMDJSON_STAGE1_LUT_U32_COUNT (4 * 256 * 4 + 256 * 8)

/** Exact worst-case extra uint32_t entries written past out[N_out] (32 bytes). */
#define SIMDJSON_STAGE1_OUT_SLACK_U32 8

/**
 * Populate a 24,576-byte (6,144 uint32_t) Stage 1 bitmask LUT buffer.
 * Layout:
 *   - lut[c*1024 + m*4 + j] = bits(m)[j] + 8*c   (c in 0..3, m in 0..255, j in 0..3)
 *   - lut[4096   + m*8 + j] = bits(m)[j]         (m in 0..255, j in 0..7)
 */
void simdjson_stage1_init_lut(uint32_t *lut);

/**
 * Verified AArch64 Stage 1 JSON structural indexer + RFC 3629 UTF-8 validator
 * (machine code proved correct in SimdJson/Proofs/Stage1Correct.lean: `stage1_correct`).
 *
 * Writes to `out` the byte offset of every structural character (`{}[]:,`), every unescaped
 * quote (opening AND closing), and the first byte of every scalar outside strings.
 *
 * Preconditions:
 *   - `buf[0 .. len)` readable (0 bytes of input padding required)
 *   - `len < 2^31`
 *   - `out[0 .. len + SIMDJSON_STAGE1_OUT_SLACK_U32)` writable
 *   - `lut[0 .. SIMDJSON_STAGE1_LUT_U32_COUNT)` initialized by `simdjson_stage1_init_lut`
 *   - `extra[0]` (in) points at a writable bitmap of at least `(len + 63) / 64` uint64_t words
 *   - `extra[1]` writable
 *
 * Returns:
 *   - >= 0: count of structural byte offsets written to `out[0 .. ret)`
 *   -   -1: valid UTF-8, unclosed string literal at EOF
 *   -   -2: invalid RFC 3629 UTF-8
 *
 * On return (whatever the return value):
 *   - bitmap word `b` holds the backslash mask of input block `b` (bit `j` set iff
 *     `buf[64*b + j] == '\\'`), for every `b < (len + 63) / 64`
 *   - `extra[1]` is the byte offset of the first 64-byte block containing a backslash,
 *     or UINT64_MAX if the input has none
 */
int64_t simdjson_stage1_lut(
    const uint8_t  *buf,
    size_t          len,
    uint32_t       *out,
    const uint32_t *lut,
    uint64_t       *extra
);

/**
 * Convenience wrapper using an internally initialized static 24 KB LUT and an internal
 * grow-only backslash bitmap (discarded). Not thread-safe.
 */
int64_t simdjson_stage1(
    const uint8_t *buf,
    size_t         len,
    uint32_t      *out
);

#ifdef __cplusplus
}
#endif

#endif /* VERIFIED_SIMDJSON_H */
