// The 13392-byte table block the assembly Stage 2 kernel takes:
//   [0,256)       value class: 0 bad, 1 number, 2 string, 3 't', 4 'f', 5 'n', 6 '[', 7 '{' (8 '-' if minus_class)
//   [256,512)     1 if the byte may directly follow a number or literal (whitespace , ] })
//   [512,768)     escape map: for \x, the decoded byte; 1 for 'u'; 0 if \x is not an escape
//   [768,1024)    hex digit value, 0xff if not a hex digit
//   [1024,1152)   double(10^0) .. double(10^15) as IEEE-754 binary64 (16 * 8 = 128 bytes)
//   [1184,2720)   fast_pow5[-48..+47]: (power_of_five_128[q].hi, ((217706*q)>>16)+1086) at offset 1952 + 16*q
//   [2720,13136)  power_of_five_128 for q in [-342, +308]: 16 bytes (hi, lo) at offset 8192 + 16*q
//                 (so x7 + 8192 = &power_of_five_128[q=0], addressable via `add x, x7, #2, lsl #12`)
//   [13136,13232) 6 x 16-byte NEON constants (v18..v23) for unified branchless number parsing
//   [13232,13392) 10^0 .. 10^19 as 64-bit little-endian words (20 * 8 = 160 bytes)
#pragma once
#include <cstdint>
#include <cstring>
#include <initializer_list>
#include <vector>

namespace s2_tables_detail {

// Compute the exact 128-bit normalized power-of-5 entry (hi, lo) for q in [-342, 308]:
//   q >= 0: floor(5^q * 2^(128 - bitlen(5^q)))
//   q <  0: ceil(2^(bitlen(5^-q) + 127) / 5^-q) = floor(...) + 1
// Every entry has MSB (bit 127) == 1.
inline void fill_power_of_five_128(uint64_t *out_q0) {
  auto big_mul5 = [](std::vector<uint32_t> &a) {
    uint64_t c = 0;
    for (uint32_t &w : a) {
      uint64_t v = (uint64_t)w * 5 + c;
      w = (uint32_t)v;
      c = v >> 32;
    }
    if (c) a.push_back((uint32_t)c);
  };
  auto big_bitlen = [](const std::vector<uint32_t> &a) -> int {
    int i = (int)a.size() - 1;
    while (i > 0 && a[i] == 0) i--;
    if (a[i] == 0) return 0;
    return i * 32 + (32 - __builtin_clz(a[i]));
  };
  auto big_get_bit = [](const std::vector<uint32_t> &a, int bit) -> uint32_t {
    if (bit < 0) return 0;
    size_t wi = (size_t)(bit >> 5);
    if (wi >= a.size()) return 0;
    return (a[wi] >> (bit & 31)) & 1u;
  };

  // q >= 0: 0..308
  std::vector<uint32_t> p = {1};
  for (int q = 0; q <= 308; q++) {
    int bl = big_bitlen(p);
    uint64_t hi = 0, lo = 0;
    for (int k = 0; k < 64; k++) hi = (hi << 1) | big_get_bit(p, bl - 1 - k);
    for (int k = 0; k < 64; k++) lo = (lo << 1) | big_get_bit(p, bl - 65 - k);
    out_q0[2 * q] = hi;
    out_q0[2 * q + 1] = lo;
    big_mul5(p);
  }

  // q < 0: -1..-342
  // Compute floor(2^(bl + 127) / 5^(-q)) + 1 via 128-bit restoring division.
  p = {1};
  for (int m = 1; m <= 342; m++) {
    big_mul5(p);
    int bl = big_bitlen(p);
    // Start with rem = 2^(bl - 1), then shift left 128 times (for bit 127 down to 0).
    // Notice 2^(bl - 1) < p < 2^bl.
    size_t nwords = p.size() + 1;
    std::vector<uint32_t> rem(nwords, 0);
    rem[(size_t)((bl - 1) >> 5)] = 1u << ((bl - 1) & 31);
    uint64_t hi = 0, lo = 0;
    for (int step = 0; step < 128; step++) {
      // rem <<= 1
      uint32_t carry = 0;
      for (size_t i = 0; i < nwords; i++) {
        uint32_t next = rem[i] >> 31;
        rem[i] = (rem[i] << 1) | carry;
        carry = next;
      }
      // compare rem >= p
      bool ge = true;
      for (size_t i = nwords; i-- > 0;) {
        uint32_t pw = i < p.size() ? p[i] : 0;
        if (rem[i] != pw) { ge = rem[i] > pw; break; }
      }
      uint64_t bit = 0;
      if (ge) {
        bit = 1;
        uint64_t borrow = 0;
        for (size_t i = 0; i < nwords; i++) {
          uint64_t pw = i < p.size() ? p[i] : 0;
          uint64_t diff = (uint64_t)rem[i] - pw - borrow;
          rem[i] = (uint32_t)diff;
          borrow = (diff >> 63) & 1;
        }
      }
      if (step < 64) hi = (hi << 1) | bit;
      else lo = (lo << 1) | bit;
    }
    // +1 for ceil (5^m never divides 2^(bl+127), so remainder is always nonzero)
    lo += 1;
    if (lo == 0) hi += 1;
    out_q0[2 * (-m)] = hi;
    out_q0[2 * (-m) + 1] = lo;
  }
}

}  // namespace s2_tables_detail

// minus_class: give '-' its own value class 8 (kernels from k2 on)
inline const uint8_t *s2_tables(bool minus_class = false) {
  alignas(16) static uint8_t tabs[2][13392];
  static bool inits[2] = {false, false};
  uint8_t *t = tabs[minus_class];
  bool &init = inits[minus_class];
  if (!init) {
    memset(t, 0, sizeof(tabs[0]));
    for (int c = '0'; c <= '9'; c++) t[c] = 1;
    t['-'] = minus_class ? 8 : 1; t['"'] = 2; t['t'] = 3; t['f'] = 4; t['n'] = 5; t['['] = 6; t['{'] = 7;
    for (int c : {0x20, 0x09, 0x0a, 0x0d, 0x2c, 0x5d, 0x7d}) t[256 + c] = 1;
    t[512 + '"'] = '"'; t[512 + '\\'] = '\\'; t[512 + '/'] = '/'; t[512 + 'b'] = 8; t[512 + 'f'] = 12;
    t[512 + 'n'] = 10; t[512 + 'r'] = 13; t[512 + 't'] = 9; t[512 + 'u'] = 1;
    memset(t + 768, 0xff, 256);
    for (int c = '0'; c <= '9'; c++) t[768 + c] = c - '0';
    for (int c = 'a'; c <= 'f'; c++) t[768 + c] = c - 'a' + 10;
    for (int c = 'A'; c <= 'F'; c++) t[768 + c] = c - 'A' + 10;
    uint64_t p = 1;
    for (int k = 0; k < 20; k++, p *= 10) {
      memcpy(t + 13232 + 8 * k, &p, 8);
      if (k < 16) {
        double d = static_cast<double>(p);
        memcpy(t + 1024 + 8 * k, &d, 8);
      }
    }
    uint64_t *p5_q0 = reinterpret_cast<uint64_t *>(t + 8192);
    s2_tables_detail::fill_power_of_five_128(p5_q0);
    // fast_pow5[q] for q in [-48, +47] stored at offset 1952 + 16*q (covers [1184, 2720))
    uint64_t *fast_p5_q0 = reinterpret_cast<uint64_t *>(t + 1952);
    for (int q = -48; q <= 47; q++) {
      fast_p5_q0[2 * q] = p5_q0[2 * q];
      int64_t be = (((int64_t)217706 * q) >> 16) + 1086;  // 1087 - 1 so real_exp = be - lz + upperbit
      fast_p5_q0[2 * q + 1] = static_cast<uint64_t>(be);
    }
    // NEON constants for unified branchless number parsing at [13136, 13232)
    static const uint8_t v18[16] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
    static const uint8_t v19[16] = {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18};
    static const uint8_t v20[16] = {2, 236, 1, 236, 0, 236, 236, 236, 0, 0, 0, 0, 0, 0, 0, 0};
    static const uint8_t v21[16] = {10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1, 10, 1};
    static const uint16_t v22[8] = {100, 1, 100, 1, 100, 1, 100, 1};
    static const uint32_t v23[4] = {10000, 1, 10000, 1};
    memcpy(t + 13136, v18, 16);
    memcpy(t + 13152, v19, 16);
    memcpy(t + 13168, v20, 16);
    memcpy(t + 13184, v21, 16);
    memcpy(t + 13200, v22, 16);
    memcpy(t + 13216, v23, 16);
    init = true;
  }
  return t;
}
