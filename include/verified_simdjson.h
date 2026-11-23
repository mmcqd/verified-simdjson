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
 * Verified AArch64 Stage 1 JSON structural indexer + RFC 3629 UTF-8 validator.
 *
 * Preconditions:
 *   - `buf[0 .. len)` readable (0 bytes of input padding required)
 *   - `len < 2^32`
 *   - `out[0 .. len + SIMDJSON_STAGE1_OUT_SLACK_U32)` writable
 *   - `lut[0 .. SIMDJSON_STAGE1_LUT_U32_COUNT)` initialized by `simdjson_stage1_init_lut`
 *
 * Returns:
 *   - >= 0: count of structural byte offsets written to `out[0 .. ret)`
 *   -   -1: valid UTF-8, unclosed string literal at EOF
 *   -   -2: invalid RFC 3629 UTF-8
 */
int64_t simdjson_stage1_lut(
    const uint8_t  *buf,
    size_t          len,
    uint32_t       *out,
    const uint32_t *lut
);

/** Convenience wrapper using an internally initialized static 24 KB LUT. */
int64_t simdjson_stage1(
    const uint8_t *buf,
    size_t         len,
    uint32_t      *out
);

#ifdef __cplusplus
}
#endif

#endif /* VERIFIED_SIMDJSON_H */
