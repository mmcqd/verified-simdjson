// Stage 2 speed lab: shared definitions.
//
// Tape format v0 (64-bit words, tag in the top byte):
//   'r' | index of the final root word          first word;  final word is 'r' | 0
//   '[' / '{' | index of the matching close word
//   ']' / '}' | index of the matching open word
//   '"' | len << 32 | offset     escape-free string: `len` bytes at input offset `offset` (len < 2^24)
//   'e' | len << 32 | offset     string with escapes: `len` decoded bytes at string-buffer offset
//   'l' ; value                  integer in int64 range        (2 words)
//   'u' ; value                  integer in (2^63, 2^64) range (2 words)
//   'd' | offset ; len           any other number: its text is `len` bytes at input offset (2 words)
//   't' 'f' 'n'                  literals
#pragma once
#include <cstddef>
#include <cstdint>

#define S2_TAG(c) ((uint64_t)(uint8_t)(c) << 56)
#define S2_MAX_DEPTH 1024

enum : int64_t { S2_ERR_SYNTAX = -1, S2_ERR_DEPTH = -2, S2_ERR_UNSUPPORTED = -3 };

// Extra Stage 1 outputs some candidates assume (computed by a slow reference pass in the lab;
// a real kernel would get them from a modified Stage 1).
struct S1Ext {
  const uint32_t *idxq;      // structural indices that also include each string's CLOSING quote
  size_t n_idxq;
  const uint64_t *bsmask;    // bit i of word k: byte 64k+i is a backslash
  bool any_backslash;        // the document contains a backslash
  uint64_t ext2[2];          // {bitmap, bs_start} exactly as stage1x writes them
  bool ctrl_in_string;       // some string contains an unescaped byte < 0x20
};

// A candidate Stage 2. `buf` has >= 64 readable bytes of padding after `len`. `idx[0..n)` are the
// Stage 1 structural indices (followed by at least 8 entries equal to `len`). Returns the number
// of tape words written (> 0) or a negative S2_ERR_*.
typedef int64_t (*s2_fn)(const uint8_t *buf, size_t len, const uint32_t *idx, size_t n,
                         uint64_t *tape, uint8_t *strbuf, const S1Ext *ext);

struct S2Cand { const char *name; s2_fn fn; int fmt; };   // fmt 1: bracket/root payloads are byte distances
