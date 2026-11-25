// k3: the assembly kernel asm/exp2/k3.S.
#include "s2.h"
#include "s2_tables.h"
#include <initializer_list>
extern "C" int64_t simdjson_stage2_k3(const uint8_t *buf, size_t len, uint32_t *idx, size_t n, uint64_t *tape,
                                      uint8_t *strbuf, const uint64_t *ext, const uint8_t *tables);
int64_t s2_k3(const uint8_t *buf, size_t len, const uint32_t *, size_t, uint64_t *tape, uint8_t *strbuf,
              const S1Ext *ext) {
  return simdjson_stage2_k3(buf, len, const_cast<uint32_t *>(ext->idxq), ext->n_idxq, tape, strbuf, ext->ext2,
                            s2_tables(true));
}
