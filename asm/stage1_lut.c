#include "verified_simdjson.h"

void simdjson_stage1_init_lut(uint32_t *lut) {
    for (uint32_t m = 0; m < 256; m++) {
        uint32_t tmp[8] = {0, 0, 0, 0, 0, 0, 0, 0};
        uint32_t k = 0;
        for (uint32_t b = 0; b < 8; b++) {
            if ((m >> b) & 1u) {
                tmp[k++] = b;
            }
        }
        for (uint32_t c = 0; c < 4; c++) {
            for (uint32_t j = 0; j < 4; j++) {
                lut[c * 1024 + m * 4 + j] = tmp[j] + c * 8u;
            }
        }
        for (uint32_t j = 0; j < 8; j++) {
            lut[4096 + m * 8 + j] = tmp[j];
        }
    }
}

static uint32_t g_stage1_lut[SIMDJSON_STAGE1_LUT_U32_COUNT] __attribute__((aligned(64)));
static int g_stage1_lut_ready = 0;

int64_t simdjson_stage1(const uint8_t *buf, size_t len, uint32_t *out) {
    if (!g_stage1_lut_ready) {
        simdjson_stage1_init_lut(g_stage1_lut);
        g_stage1_lut_ready = 1;
    }
    return simdjson_stage1_lut(buf, len, out, g_stage1_lut);
}
