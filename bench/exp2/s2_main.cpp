// Stage 2 speed lab harness.
//   s2lab bench [iters]            time every candidate on the standard inputs, vs simdjson
//   s2lab check LISTFILE CAND      print "R" or "A <canon>" per file (compared with the Lean spec
//                                  by scripts/spec/check_json_spec.py kernel ...)
#include "s2.h"
#include "s2_tables.h"
#include "verified_simdjson.h"
#include <simdjson.h>
#include <algorithm>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <string>
#include <vector>

extern "C" int64_t simdjson_stage1x(const uint8_t *buf, size_t len, uint32_t *out, const uint32_t *lut,
                                    uint64_t *extra);
extern "C" int64_t simdjson_stage2_k3(const uint8_t *buf, size_t len, uint32_t *idx, size_t n, uint64_t *tape,
                                      uint8_t *strbuf, const uint64_t *ext, const uint8_t *tables);
static uint32_t g_lut[SIMDJSON_STAGE1_LUT_U32_COUNT];

#define C(n) int64_t n(const uint8_t *, size_t, const uint32_t *, size_t, uint64_t *, uint8_t *, const S1Ext *);
#include "cands.inc"
#undef C
static S2Cand cands[] = {
#define C(n) {#n, n, ((#n)[3] == 'k' ? ((#n)[4] == '3' ? 2 : 1) : 0)},
#include "cands.inc"
#undef C
};
static const size_t n_cands = sizeof(cands) / sizeof(cands[0]);

// ------------------------------------------------------------------ input preparation

struct Doc {
  std::string name;
  std::vector<uint8_t> buf;      // len + 64 bytes of padding
  size_t len = 0;
  std::vector<uint32_t> idx;     // n + 8 sentinel entries (= len)
  int64_t s1 = 0;                // Stage 1 return value
  size_t n = 0;
  std::vector<uint32_t> idxq;
  std::vector<uint64_t> bsmask;
  S1Ext ext{};
  std::vector<uint64_t> tape;
  std::vector<uint8_t> strbuf;
  bool s1x_ok = true;
};

static void prepare(Doc &d, const std::string &raw, uint8_t pad) {
  d.len = raw.size();
  d.buf.assign(d.len + 64, pad);
  memcpy(d.buf.data(), raw.data(), d.len);
  d.idx.assign(d.len + 16 + 8, 0);
  d.s1 = simdjson_stage1(d.buf.data(), d.len, d.idx.data());
  size_t nfull = d.s1 > 0 ? (size_t)d.s1 : 0;
  // Reference pass for the extended Stage 1 outputs.
  d.bsmask.assign(d.len / 64 + 2, 0);
  bool any_bs = false, ctrl = false;
  for (size_t k = 0; k < d.len; k++)
    if (d.buf[k] == '\\') { d.bsmask[k >> 6] |= 1ull << (k & 63); any_bs = true; }
  // Stage 1 (asm/stage1.S) indexes opening AND closing quotes: that is `idxq`, what k3 consumes.
  // The older candidates take the index without closing quotes (`idx`), so drop the entry after
  // every opening quote (inside a string Stage 1 emits nothing but the closing quote).
  d.idxq.assign(d.idx.begin(), d.idx.begin() + (std::ptrdiff_t)nfull);
  d.n = 0;
  for (size_t k = 0; k < nfull; k++) {
    uint32_t p = d.idxq[k];
    d.idx[d.n++] = p;
    if (d.buf[p] == '"') k++;                 // skip its closing quote
  }
  for (size_t k = 0; k < 8; k++) d.idx[d.n + k] = (uint32_t)d.len;
  size_t nq = d.idxq.size();
  for (size_t k = 0; k < 8; k++) d.idxq.push_back((uint32_t)d.len);
  d.ext.idxq = d.idxq.data();
  d.ext.n_idxq = nq;
  d.ext.bsmask = d.bsmask.data();
  d.ext.any_backslash = any_bs;
  d.ext.ext2[0] = (uint64_t)d.bsmask.data();
  d.ext.ext2[1] = ~0ull;
  for (size_t k = 0; k < d.bsmask.size(); k++) if (d.bsmask[k]) { d.ext.ext2[1] = 64 * k; break; }
  d.ext.ctrl_in_string = ctrl;
  d.tape.assign(2 * d.len + 64, 0);
  d.strbuf.assign(3 * d.len + 64, 0);
  // The real thing: the extended Stage 1 kernel must reproduce the reference pass exactly.
  std::vector<uint32_t> xi(d.len + 16 + 8, 0);
  std::vector<uint64_t> xb(d.len / 64 + 2, 0);
  uint64_t extra[2] = {(uint64_t)xb.data(), 0};
  int64_t xr = simdjson_stage1x(d.buf.data(), d.len, xi.data(), g_lut, extra);
  // Reference for the control-character check, independent of whether Stage 1 succeeded: a byte
  // < 0x20 strictly inside a string, with strings delimited as Stage 1 does (a backslash escapes
  // the next byte everywhere). The kernel returns -3 at once, before any other error.
  bool ctrl_ref = false;
  {
    bool in_str = false, esc = false;
    for (size_t k = 0; k < d.len; k++) {
      uint8_t b = d.buf[k];
      if (in_str && b < 0x20) ctrl_ref = true;
      if (esc) { esc = false; continue; }
      if (b == '\\') esc = true;
      else if (b == '"') in_str = !in_str;
    }
  }
  ctrl = ctrl_ref;
  d.ext.ctrl_in_string = ctrl;
  bool same;
  if (d.s1 < 0) same = (xr == d.s1);
  else {
    same = xr == (int64_t)nq && memcmp(xi.data(), d.idxq.data(), nq * 4) == 0 &&
           (extra[1] == ~0ull) == !any_bs && xb == d.bsmask;
    if (same && any_bs) {
      size_t first = 0;
      while (!d.bsmask[first]) first++;
      same = extra[1] == 64 * first;
    }
  }
  // What lies past the bitmap's last word is unspecified: make it hostile.
  for (size_t k = (d.len ? (d.len - 1) / 64 + 1 : 0); k < d.bsmask.size(); k++) d.bsmask[k] = ~0ull;
  if (!same) { fprintf(stderr, "stage1x MISMATCH on %s (ret %lld, ref %lld, nq %zu, ctrl %d)\n", d.name.c_str(),
                       (long long)xr, (long long)d.s1, nq, (int)ctrl); d.s1x_ok = false; }
}

static int64_t run(const S2Cand &c, Doc &d) {
  if (d.s1 < 0) return S2_ERR_SYNTAX;
  return c.fn(d.buf.data(), d.len, d.idx.data(), d.n, d.tape.data(), d.strbuf.data(), &d.ext);
}

// ------------------------------------------------------------------ canonical rendering of a tape

static void hex(const uint8_t *p, size_t n, std::string &o) {
  static const char *H = "0123456789abcdef";
  o += '"';
  for (size_t k = 0; k < n; k++) { o += H[p[k] >> 4]; o += H[p[k] & 15]; }
  o += '"';
}

static void canon_decimal(bool neg, std::string digits, __int128 e, std::string &o) {
  size_t z = 0;
  while (z < digits.size() && digits[z] == '0') z++;
  digits.erase(0, z);
  if (digits.empty()) { digits = "0"; e = 0; }
  else while (digits.back() == '0') { digits.pop_back(); e++; }
  o += '#'; o += neg ? '-' : '+'; o += digits; o += 'e';
  bool en = e < 0;
  unsigned __int128 a = en ? (unsigned __int128)(-e) : (unsigned __int128)e;
  std::string es;
  do { es.insert(es.begin(), (char)('0' + (int)(a % 10))); a /= 10; } while (a);
  if (en) o += '-';
  o += es;
}

// Returns false if the number text cannot be rendered exactly by this helper (huge exponent).
static bool canon_text_number(const uint8_t *p, size_t n, std::string &o) {
  size_t k = 0;
  bool neg = false;
  if (k < n && p[k] == '-') { neg = true; k++; }
  std::string digits;
  while (k < n && p[k] >= '0' && p[k] <= '9') digits += (char)p[k++];
  __int128 e = 0;
  if (k < n && p[k] == '.') { k++; while (k < n && p[k] >= '0' && p[k] <= '9') { digits += (char)p[k++]; e--; } }
  if (k < n && (p[k] == 'e' || p[k] == 'E')) {
    k++;
    bool en = false;
    if (k < n && (p[k] == '+' || p[k] == '-')) { en = p[k] == '-'; k++; }
    if (n - k > 30) return false;
    __int128 x = 0;
    while (k < n) x = x * 10 + (p[k++] - '0');
    e += en ? -x : x;
  }
  canon_decimal(neg, digits, e, o);
  return true;
}

static int g_fmt = 0;
static bool render(const Doc &d, size_t &t, std::string &o) {
  uint64_t w = d.tape[t];
  uint8_t tag = (uint8_t)(w >> 56);
  uint64_t pay = w & 0x00ffffffffffffffull;
  if (g_fmt == 2) {
    switch (tag) {
      case '"': {
        uint32_t slen = 0;
        memcpy(&slen, d.strbuf.data() + pay, 4);
        hex(d.strbuf.data() + pay + 4, slen, o);
        t++;
        return true;
      }
      case 't': o += 't'; t++; return true;
      case 'f': o += 'f'; t++; return true;
      case 'n': o += 'n'; t++; return true;
      case 'l': {
        int64_t v = (int64_t)d.tape[t + 1];
        bool neg = v < 0;
        uint64_t a = neg ? (uint64_t)0 - (uint64_t)v : (uint64_t)v;
        canon_decimal(neg, std::to_string(a), 0, o);
        t += 2;
        return true;
      }
      case 'u': canon_decimal(false, std::to_string(d.tape[t + 1]), 0, o); t += 2; return true;
      case 'd': {
        char buf[32];
        snprintf(buf, sizeof(buf), "#d:%016llx", (unsigned long long)d.tape[t + 1]);
        o += buf;
        t += 2;
        return true;
      }
      case '[': {
        size_t close = (size_t)(uint32_t)pay - 1;
        o += '['; t++;
        bool first = true;
        while (t < close) { if (!first) o += ','; first = false; if (!render(d, t, o)) return false; }
        if (t != close || (d.tape[t] >> 56) != ']') { o += "<BAD ]>"; return true; }
        o += ']'; t++; return true;
      }
      case '{': {
        size_t close = (size_t)(uint32_t)pay - 1;
        o += '{'; t++;
        bool first = true;
        while (t < close) {
          if (!first) o += ','; first = false;
          if (!render(d, t, o)) return false;
          o += ':';
          if (!render(d, t, o)) return false;
        }
        if (t != close || (d.tape[t] >> 56) != '}') { o += "<BAD }>"; return true; }
        o += '}'; t++; return true;
      }
      default: o += "<BAD TAG>"; t++; return true;
    }
  }
  switch (tag) {
    case '"': hex(d.buf.data() + (uint32_t)pay, pay >> 32, o); t++; return true;
    case 'e': hex(d.strbuf.data() + (uint32_t)pay, pay >> 32, o); t++; return true;
    case 'S': hex(d.buf.data() + (uint32_t)pay, d.tape[t + 1], o); t += 2; return true;
    case 'E': hex(d.strbuf.data() + (uint32_t)pay, d.tape[t + 1], o); t += 2; return true;
    case 't': o += 't'; t++; return true;
    case 'f': o += 'f'; t++; return true;
    case 'n': o += 'n'; t++; return true;
    case 'l': {
      int64_t v = (int64_t)d.tape[t + 1];
      bool neg = v < 0;
      uint64_t a = neg ? (uint64_t)0 - (uint64_t)v : (uint64_t)v;
      canon_decimal(neg, std::to_string(a), 0, o); t += 2; return true;
    }
    case 'u': canon_decimal(false, std::to_string(d.tape[t + 1]), 0, o); t += 2; return true;
    case 'd': { bool ok = canon_text_number(d.buf.data() + (uint32_t)pay, d.tape[t + 1], o); t += 2; return ok; }
    case '[': {
      size_t close = g_fmt ? t + (size_t)(pay / 8) : (size_t)pay;
      o += '['; t++;
      bool first = true;
      while (t < close) { if (!first) o += ','; first = false; if (!render(d, t, o)) return false; }
      if (t != close || (d.tape[t] >> 56) != ']') { o += "<BAD ]>"; return true; }
      o += ']'; t++; return true;
    }
    case '{': {
      size_t close = g_fmt ? t + (size_t)(pay / 8) : (size_t)pay;
      o += '{'; t++;
      bool first = true;
      while (t < close) {
        if (!first) o += ','; first = false;
        if (!render(d, t, o)) return false;
        o += ':';
        if (!render(d, t, o)) return false;
      }
      if (t != close || (d.tape[t] >> 56) != '}') { o += "<BAD }>"; return true; }
      o += '}'; t++; return true;
    }
    default: o += "<BAD TAG>"; t++; return true;
  }
}

// "R", "A <canon>", or "S" (accepted, but not exactly renderable here).
static std::string verdict(const S2Cand &c, Doc &d) {
  int64_t r = run(c, d);
  if (r < 0) return "R";
  std::string o = "A ";
  size_t t = 1;
  g_fmt = c.fmt;
  uint64_t rootpay = d.tape[0] & 0x00ffffffffffffffull;
  if (c.fmt == 2) {
    if ((d.tape[0] >> 56) != 'r' || rootpay != (uint64_t)r) return "A <BAD ROOT>";
  } else {
    if ((d.tape[0] >> 56) != 'r' || (c.fmt ? rootpay / 8 : rootpay) != (uint64_t)r - 1) return "A <BAD ROOT>";
  }
  if (!render(d, t, o)) return "S";
  if (t != (size_t)r - 1) o += "<BAD END>";
  return o;
}

// ------------------------------------------------------------------ inputs

static std::string read_file(const std::string &p) {
  std::ifstream f(p, std::ios::binary);
  return std::string((std::istreambuf_iterator<char>(f)), std::istreambuf_iterator<char>());
}

static std::string make_synthetic_json(size_t target_bytes) {
  std::string out = "{\"records\":[\n";
  size_t i = 0;
  while (out.size() < target_bytes) {
    if (i > 0) out += ",\n";
    out += "  {\"id\":" + std::to_string(1000000 + i) + ",\"user\":\"alice_dev_" + std::to_string(i % 997) +
           "\",\"text\":\"hello \\\"world\\\" from apple m4 pro! \\n item #" + std::to_string(i) +
           "\",\"active\":" + ((i & 1) ? "true" : "false") + ",\"score\":" + std::to_string(i % 100) + "." +
           std::to_string((i * 37) % 1000) + ",\"tags\":[\"lean4\",\"arm64\",\"simd\",\"json\"],\"meta\":null}";
    i++;
  }
  out += "\n]}\n";
  return out;
}
static std::string make_dense_json(size_t target_bytes) {
  std::string out = "[";
  while (out.size() < target_bytes) {
    if (out.size() > 1) out += ",";
    out += "[1,2,3,4,5,6,7,8,9,0,true,false,null,{\"a\":1,\"b\":2}]";
  }
  out += "]";
  return out;
}
static std::string make_utf8_json(size_t target_bytes) {
  std::string out = "{\"items\":[";
  size_t i = 0;
  while (out.size() < target_bytes) {
    if (i > 0) out += ",";
    out += "{\"msg\":\"héllo 世界 🚀 café naïve 日本語テスト #" + std::to_string(i) + "\"}";
    i++;
  }
  out += "]}";
  return out;
}

static double median_seconds(std::vector<double> v) {
  std::sort(v.begin(), v.end());
  size_t m = v.size() / 2;
  return (v.size() & 1) ? v[m] : 0.5 * (v[m - 1] + v[m]);
}

template <class F> static double time_once(F &&f) {
  auto a = std::chrono::steady_clock::now();
  f();
  auto b = std::chrono::steady_clock::now();
  return std::chrono::duration<double>(b - a).count();
}

static inline int64_t parse_k3_combined(const uint8_t *buf, size_t len, uint32_t *idx, uint64_t *bsmask,
                                        uint64_t *tape, uint8_t *strbuf, const uint8_t *tables) {
  uint64_t extra[2] = {(uint64_t)bsmask, 0};
  int64_t n = simdjson_stage1x(buf, len, idx, g_lut, extra);
  if (n <= 0) return -1;
  return simdjson_stage2_k3(buf, len, idx, (size_t)n, tape, strbuf, extra, tables);
}

static inline bool parse_dbl_text(const uint8_t *p, size_t /*len*/, double &out) {
  auto r = simdjson::arm64::numberparsing::parse_double(p);
  if (r.error()) return false;
  out = r.value_unsafe();
  return true;
}

struct WalkSum {
  uint64_t nodes = 0;
  uint64_t str_bytes = 0;
  uint64_t str_hash = 0;
  uint64_t int_sum = 0;
  uint64_t dbl_bits = 0;
  uint64_t lit_sum = 0;

  inline void add_str(const char *p, size_t n) {
    nodes++;
    str_bytes += n;
    uint64_t h = n;
    if (n) h ^= ((uint64_t)(uint8_t)p[0] << 8) | (uint64_t)(uint8_t)p[n - 1];
    str_hash ^= h;
  }
  inline void add_i64(int64_t v) { nodes++; int_sum += (uint64_t)v; }
  inline void add_u64(uint64_t v) { nodes++; int_sum += v; }
  inline void add_dbl(double v) {
    nodes++;
    uint64_t b;
    memcpy(&b, &v, 8);
    dbl_bits += b;
  }
  inline void add_bool(bool b) { nodes++; lit_sum += b ? 1 : 2; }
  inline void add_null() { nodes++; lit_sum += 3; }
  inline uint64_t mix() const {
    return nodes ^ (str_bytes * 0x9e3779b97f4a7c15ull) ^ str_hash ^ int_sum ^ dbl_bits ^ lit_sum;
  }
  bool operator==(const WalkSum &o) const {
    return nodes == o.nodes && str_bytes == o.str_bytes && str_hash == o.str_hash &&
           int_sum == o.int_sum && dbl_bits == o.dbl_bits && lit_sum == o.lit_sum;
  }
};

static void walk_dom(simdjson::dom::element el, WalkSum &s) {
  switch (el.type()) {
    case simdjson::dom::element_type::ARRAY:
      s.nodes++;
      for (simdjson::dom::element child : simdjson::dom::array(el)) walk_dom(child, s);
      break;
    case simdjson::dom::element_type::OBJECT:
      s.nodes++;
      for (auto field : simdjson::dom::object(el)) {
        s.add_str(field.key.data(), field.key.size());
        walk_dom(field.value, s);
      }
      break;
    case simdjson::dom::element_type::INT64: s.add_i64(int64_t(el)); break;
    case simdjson::dom::element_type::UINT64: s.add_u64(uint64_t(el)); break;
    case simdjson::dom::element_type::DOUBLE: s.add_dbl(double(el)); break;
    case simdjson::dom::element_type::STRING: {
      std::string_view sv = std::string_view(el);
      s.add_str(sv.data(), sv.size());
      break;
    }
    case simdjson::dom::element_type::BOOL: s.add_bool(bool(el)); break;
    case simdjson::dom::element_type::NULL_VALUE: s.add_null(); break;
  }
}

template <class T> static void walk_od(T &&el, WalkSum &s) {
  simdjson::ondemand::json_type t;
  if (el.type().get(t)) abort();
  switch (t) {
    case simdjson::ondemand::json_type::array: {
      s.nodes++;
      simdjson::ondemand::array arr;
      if (el.get_array().get(arr)) abort();
      for (auto child : arr) {
        simdjson::ondemand::value v;
        if (child.get(v)) abort();
        walk_od(v, s);
      }
      break;
    }
    case simdjson::ondemand::json_type::object: {
      s.nodes++;
      simdjson::ondemand::object obj;
      if (el.get_object().get(obj)) abort();
      for (auto field : obj) {
        std::string_view key;
        if (field.unescaped_key().get(key)) abort();
        s.add_str(key.data(), key.size());
        simdjson::ondemand::value v;
        if (field.value().get(v)) abort();
        walk_od(v, s);
      }
      break;
    }
    case simdjson::ondemand::json_type::number: {
      simdjson::ondemand::number num;
      if (el.get_number().get(num)) abort();
      switch (num.get_number_type()) {
        case simdjson::ondemand::number_type::signed_integer: s.add_i64(num.get_int64()); break;
        case simdjson::ondemand::number_type::unsigned_integer: s.add_u64(num.get_uint64()); break;
        case simdjson::ondemand::number_type::floating_point_number: s.add_dbl(num.get_double()); break;
        default: {
          double d;
          if (el.get_double().get(d)) abort();
          s.add_dbl(d);
          break;
        }
      }
      break;
    }
    case simdjson::ondemand::json_type::string: {
      std::string_view sv;
      if (el.get_string().get(sv)) abort();
      s.add_str(sv.data(), sv.size());
      break;
    }
    case simdjson::ondemand::json_type::boolean: {
      bool b;
      if (el.get_bool().get(b)) abort();
      s.add_bool(b);
      break;
    }
    case simdjson::ondemand::json_type::null:
      if (el.is_null().error()) abort();
      s.add_null();
      break;
    default:
      abort();
  }
}

static bool walk_k3(const uint8_t *, const uint8_t *strbuf, const uint64_t *tape, int64_t nwords, WalkSum &s) {
  for (int64_t t = 1; t < nwords - 1;) {
    uint64_t w = tape[t];
    uint8_t tag = (uint8_t)(w >> 56);
    switch (tag) {
      case '[': case '{': s.nodes++; t += 1; break;
      case ']': case '}': t += 1; break;
      case '"': {
        size_t off = (size_t)(w & 0x00ffffffffffffffull);
        uint32_t slen = 0;
        memcpy(&slen, strbuf + off, 4);
        s.add_str(reinterpret_cast<const char *>(strbuf + off + 4), slen);
        t += 1;
        break;
      }
      case 'l': s.add_i64((int64_t)tape[t + 1]); t += 2; break;
      case 'u': s.add_u64(tape[t + 1]); t += 2; break;
      case 'd': {
        double v = 0;
        memcpy(&v, &tape[t + 1], 8);
        s.add_dbl(v);
        t += 2;
        break;
      }
      case 't': s.add_bool(true); t += 1; break;
      case 'f': s.add_bool(false); t += 1; break;
      case 'n': s.add_null(); t += 1; break;
      default: return false;
    }
  }
  return true;
}

// Verify that k3's tape AND strbuf are 100% bit-for-bit identical to simdjson::dom::parser's doc!
static bool verify_dom_exact(const std::string &name, const uint64_t *k3_tape, int64_t k3_nw,
                             const uint8_t *k3_strbuf, const simdjson::dom::document &doc) {
  size_t sj_nw = (size_t)(doc.tape[0] & 0x00ffffffffffffffull);
  if ((int64_t)sj_nw != k3_nw) {
    fprintf(stderr, "TAPE LEN MISMATCH on %s: k3=%lld sj=%zu\n", name.c_str(), (long long)k3_nw, sj_nw);
    return false;
  }
  for (size_t i = 0; i < sj_nw; i++) {
    if (k3_tape[i] != doc.tape[i]) {
      fprintf(stderr, "TAPE WORD[%zu] MISMATCH on %s: k3=0x%016llx (%c) sj=0x%016llx (%c)\n",
              i, name.c_str(), (unsigned long long)k3_tape[i], (char)(k3_tape[i] >> 56),
              (unsigned long long)doc.tape[i], (char)(doc.tape[i] >> 56));
      return false;
    }
  }
  // Check every string in strbuf (4-byte length + bytes + NUL terminator)
  for (size_t i = 1; i < sj_nw - 1; ) {
    uint64_t w = k3_tape[i];
    uint8_t tag = (uint8_t)(w >> 56);
    if (tag == '"') {
      size_t off = (size_t)(w & 0x00ffffffffffffffull);
      uint32_t klen = 0, slen = 0;
      memcpy(&klen, k3_strbuf + off, 4);
      memcpy(&slen, doc.string_buf.get() + off, 4);
      if (klen != slen || memcmp(k3_strbuf + off, doc.string_buf.get() + off, 4 + slen + 1) != 0) {
        fprintf(stderr, "STRBUF MISMATCH at tape[%zu] off=%zu on %s: klen=%u slen=%u\n",
                i, off, name.c_str(), klen, slen);
        return false;
      }
      i += 1;
    } else if (tag == 'l' || tag == 'u' || tag == 'd') {
      i += 2;
    } else {
      i += 1;
    }
  }
  return true;
}

static int domtest() {
  const uint8_t *tables = s2_tables(true);
  std::vector<std::pair<std::string, std::string>> cases = {
    {"zero", "0"},
    {"neg_zero", "-0"},
    {"zero_flt", "0.0"},
    {"neg_zero_flt", "-0.0"},
    {"neg_zero_exp", "-0e0"},
    {"neg_zero_tiny_exp", "-0.0e-999"},
    {"neg_zero_huge_exp", "-0.0e+999"},
    {"neg_zero_1e999999", "-0.0000000000000000000000e+99999999999999999999"},
    {"inf_ovf_1", "1e309"},
    {"inf_ovf_2", "-1e309"},
    {"dbl_max", "1.7976931348623157e308"},
    {"dbl_max_ovf", "1.7976931348623159e308"},
    {"dbl_max_mid_down", "1.79769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497791e308"},
    {"dbl_max_mid_up",   "1.79769313486231580793728971405303415079934132710037826936173778980444968292764750946649017977587207096330286416692887910946555547851940402630657488671505820681908902000708383676273854845817711531764475730270069855571366959622842914819860834936475292719074168444365510704342711559699508093042880177904174497793e308"},
    {"underflow_pos", "1e-400"},
    {"underflow_neg", "-1e-400"},
    {"min_subnormal", "5e-324"},
    {"subnorm_half_down", "2.4703282292062327e-324"},
    {"subnorm_half_up",   "2.4703282292062328e-324"},
    {"subnorm_exact_half", "2.4703282292062327208828439643411068618252990130716238221279284125033775363510437593264991818081799618989828234772285886546332835517796989819938739800539093906315035659515570226392290858392449105184435931802849936536152500319370457678249219365623669863658480757001585769269903706311928279558551332927834338409351978015531246597263579574622766465272827220056374006485499977096599470454020828166226237857393450736339007967761930577506740176324673600968951340535537458516661134223766678604162159680461914467291840300530057530849048765391711386591646239524912623653881879636239373280423891018672348497668235089863388587925628302755995657524455507255189313690836254779186948667994968324049705821028513185451396213837722826145437693412532098591327667236328125e-324"},
    {"subnorm_just_above", "2.470328229206232720882843964341106861825299013071623822127928412503377536351043759326499181808179961898982823477228588654633283551779698981993873980053909390631503565951557022639229085839244910518443593180284993653615250031937045767824921936562366986365848075700158576926990370631192827955855133292783433840935197801553124659726357957462276646527282722005637400648549997709659947045402082816622623785739345073633900796776193057750674017632467360096895134053553745851666113422376667860416215968046191446729184030053005753084904876539171138659164623952491262365388187963623937328042389101867234849766823508986338858792562830275599565752445550725518931369083625477918694866799496832404970582102851318545139621383772282614543769341253209859132766723632812500001e-324"},
    {"subnorm_to_norm_1", "2.2250738585072013e-308"},
    {"subnorm_to_norm_2", "2.2250738585072014e-308"},
    {"subnorm_to_norm_3", "2.2250738585072011e-308"},
    {"tie_even_0", "9007199254740992.5"},
    {"tie_odd_1",  "9007199254740993.5"},
    {"tie_even_2", "9007199254740994.5"},
    {"tie_e_pos",  "18014398509481985e0"},
    {"tie_e_neg1", "18014398509481985e-1"},
    {"tie_e_neg2", "450359962737049625e-2"},
    {"tie_q23",    "75557863725914323419136e0"},
    {"mant_ovf",   "7.2057594037927933e+16"},
    {"long_pi",    "3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679"},
    {"long_int_flt", "10000000000000000000000000000000000000000000e-30"},
    {"long_zero_frac", "0.000000000000000000000000000000000000000001234567890123456789e+50"},
    {"trellis_65k", "0." + std::string(65535, '0') + "1e655360"},
    {"trellis_65k_ok", "0." + std::string(65535, '0') + "1e65536"},
    {"i64_max", "9223372036854775807"},
    {"u64_min", "9223372036854775808"},
    {"u64_max", "18446744073709551615"},
    {"u64_ovf", "18446744073709551616"},
    {"i64_min", "-9223372036854775808"},
    {"i64_ovf", "-9223372036854775809"},
    {"arr_mix", "[0,-0,0.0,-0.0,1,-1,12345678,-12345678,123456789012345,-123456789012345,9223372036854775807,9223372036854775808,18446744073709551615,-9223372036854775808,3.14,-65.613616999999977,43.420273000000009,0.696468466152,1e-5,-2.5e+10,true,false,null,[],{}]"},
    {"obj_nested", R"({"":1,"a":[1,2,3],"b":{"x":"hello","y":"escaped\n\t\"\\\/\b\f\r\u0041\u03b1\u4e2d\ud83d\ude00","long":")" + std::string(100, 'z') + R"("},"empty":{}})"},
    {"str_lens", R"(["","a","123456789012345","1234567890123456","12345678901234567","1234567890123456789012345678901","12345678901234567890123456789012","123456789012345678901234567890123"])"},
    {"bad_leading_zero", "01"},
    {"bad_neg_leading_zero", "-01"},
    {"bad_trailing_dot", "1."},
    {"bad_exp_empty", "1e"},
    {"bad_exp_sign", "1e+"},
  };
  // 70,000-element array (exercises upper 8 bits of 24-bit container count)
  {
    std::string big = "[";
    big.reserve(150000);
    for (int i = 0; i < 70000; i++) {
      if (i) big += ',';
      big += '0';
    }
    big += ']';
    cases.push_back({"arr_70k", big});
  }
  // 0.xxx and -0.xxx across 1..18 fraction digits, both array and object contexts
  {
    std::string zf = "[0.0,-0.0,0.000000000000000,-0.000000000000000";
    for (int fd = 1; fd <= 18; fd++) {
      zf += ",0.";
      for (int j = 0; j < fd; j++) zf += (char)('1' + ((fd + j) % 9));
      zf += ",-0.";
      for (int j = 0; j < fd; j++) zf += (char)('1' + ((fd + j) % 9));
    }
    zf += ",0.5]";
    cases.push_back({"zero_dot_arr", zf});
    cases.push_back({"zero_dot_obj", R"({"a":0.123,"b":-0.123456789012,"c":0,"d":-0,"e":12.345678901234,"f":-0.5})"});
    cases.push_back({"trunc_arr_flt", "[1.5"});
    cases.push_back({"trunc_arr_zflt", "[0.123456789012"});
    cases.push_back({"trunc_obj_flt", R"({"a":1.5)"});
    cases.push_back({"trunc_obj_int", R"({"a":42)"});
    // Exhaustive NEON NUMBER macro coverage in array and object contexts
    {
      std::string ia = "[", io = "{";
      for (int d = 1; d <= 18; d++) {
        if (d > 1) { ia += ','; io += ','; }
        std::string n;
        for (int j = 0; j < d; j++) n += (char)('1' + ((d + j) % 9));
        ia += n + ",-" + n;
        io += "\"p" + std::to_string(d) + "\":" + n + ",\"n" + std::to_string(d) + "\":-" + n;
      }
      ia += ",9223372036854775807,9223372036854775808,18446744073709551615,-9223372036854775808]";
      io += ",\"m1\":9223372036854775807,\"m2\":18446744073709551615,\"m3\":-9223372036854775808}";
      cases.push_back({"neon_int_lens_arr", ia});
      cases.push_back({"neon_int_lens_obj", io});
    }
    cases.push_back({"neon_flt_edges_arr",
      "[0.1,0.1234567890123,0.12345678901234,0.123456789012345,0.1234567890123456,"
      "0.12345678901234567,0.123456789012345678,0.1234567890123456789,0.12345678901234567891,"
      "-0.1234567890123456789,0.0000000000000000000,-0.0000000000000000000,"
      "1.234567890123456789,123456789012345.1234,123456789012345.12345,"
      "1234567890123456.78,123456789012345678.9]"});
    cases.push_back({"neon_exp_ties_arr",
      "[1e0,3e0,1.5e10,1e-48,1e47,1e-49,1e48,1e-342,1e-343,1e-400,-1e-400,"
      "1e308,1.7976931348623157e+308,2.2250738585072014e-308,2.2250738585072011e-308,"
      "5e-324,2e-324,-0e5,-0.0e-5,0.0000000000000000000e999,1e0000,1e00005,"
      "123456789012345678e-5,9007199254740992.5,9007199254740993.5,9007199254740994.5,"
      "18014398509481985e0,18014398509481985e-1,450359962737049625e-2,"
      "75557863725914323419136e0,7.2057594037927933e+16]"});
    cases.push_back({"neon_exp_ties_obj",
      R"({"a":1e0,"b":3e0,"c":1.5e10,"d":1e-400,"e":-1e-400,"f":18014398509481985e-1,"g":0.1234567890123456789,"h":123456789012345678e-5})"});
    cases.push_back({"neon_bad_exp1", "[1e]"});
    cases.push_back({"neon_bad_exp2", "[1e+]"});
    cases.push_back({"neon_bad_exp3", "[1e-]"});
    cases.push_back({"neon_bad_exp4", "[1e5e6]"});
    cases.push_back({"neon_bad_exp5", "[1e5.2]"});
    cases.push_back({"neon_bad_exp6", "[1.e5]"});
    cases.push_back({"neon_bad_lz1", "[01e5]"});
    cases.push_back({"neon_bad_lz2", "[-01e5]"});
    cases.push_back({"neon_bad_lz16", "[00000000000000000]"});
    cases.push_back({"neon_bad_dot15", "[123456789012345.]"});
    cases.push_back({"neon_bad_dot16", "[1234567890123456.]"});
    cases.push_back({"neon_bad_exp_ch", "[1e+a]"});
    cases.push_back({"neon_bad_delim1", R"({"a":1e5])"});
    cases.push_back({"neon_bad_delim2", "[1e5}"});
    cases.push_back({"neon_bad_delim3", "[1.5a]"});
    cases.push_back({"neon_bad_exp4d", "[1e1234a]"});
    cases.push_back({"neon_bad_inf1", R"({"a":1e500})"});
    cases.push_back({"neon_bad_inf2", "[1.7976931348623159e+308]"});
    cases.push_back({"neon_bad_inf3", "[0.1234567890123456789e500]"});
  }
  // Also add 2000 random tricky floats (including 0.xxx, negative, near-ties, long mantissas)
  uint64_t rng = 0x123456789abcdef0ull;
  auto next_rng = [&]() { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; };
  std::string arr = "[";
  for (int i = 0; i < 2000; i++) {
    if (i) arr += ',';
    if (next_rng() & 1) arr += '-';
    if ((next_rng() % 3) == 0) {
      arr += '0';
    } else {
      int id = 1 + (next_rng() % 5);
      arr += (char)('1' + (next_rng() % 9));
      for (int j = 1; j < id; j++) arr += (char)('0' + (next_rng() % 10));
    }
    int fd = 1 + (next_rng() % 25);
    arr += '.';
    for (int j = 0; j < fd; j++) arr += (char)('0' + (next_rng() % 10));
    if ((next_rng() % 4) == 0) {
      arr += ((next_rng() & 1) ? 'e' : 'E');
      int e = (int)(next_rng() % 650) - 340;
      arr += std::to_string(e);
    }
  }
  arr += "]";
  cases.push_back({"rand_2000_floats", arr});

  static const uint8_t pads[] = {' ', '9', '"', 'e', ']', 0, '.', '\\', ',', '[', '{', '-', 't', ':', '}', '0', 0xff};
  int bad = 0;
  size_t ci = 0;
  for (auto &[name, raw] : cases) {
    size_t len = raw.size();
    uint8_t pad = pads[ci++ % sizeof(pads)];
    std::vector<uint8_t> buf(len + 64, pad);
    memcpy(buf.data(), raw.data(), len);
    std::vector<uint32_t> idx(len + 16 + 8, 0);
    std::vector<uint64_t> bsmask(len / 64 + 2, 0);
    std::vector<uint64_t> tape(2 * len + 64, 0);
    std::vector<uint8_t> strbuf(3 * len + 64, 0);

    simdjson::padded_string ps(raw);
    simdjson::dom::parser dp;
    auto sr = dp.parse(ps);
    int64_t nw = parse_k3_combined(buf.data(), len, idx.data(), bsmask.data(), tape.data(), strbuf.data(), tables);
    bool sj_ok = !sr.error();
    bool k3_ok = nw > 0;
    if (sj_ok != k3_ok) {
      fprintf(stderr, "VERDICT MISMATCH on %s (pad=0x%02x): k3=%s (nw=%lld) sj=%s (err=%d)\n",
              name.c_str(), pad, k3_ok ? "OK" : "ERR", (long long)nw, sj_ok ? "OK" : "ERR", (int)sr.error());
      bad++;
    } else if (sj_ok) {
      if (!verify_dom_exact(name, tape.data(), nw, strbuf.data(), dp.doc)) bad++;
    }
  }
  // Explicitly sweep all 17 adversarial pad bytes on truncated inputs
  for (const char *trunc : {"[1.5", "[0.123456789012", "[42", "{\"a\":1.5", "{\"a\":42", "1.5", "true", "0"}) {
    std::string raw(trunc);
    size_t len = raw.size();
    simdjson::padded_string ps(raw);
    simdjson::dom::parser dp;
    auto sr = dp.parse(ps);
    bool sj_ok = !sr.error();
    for (uint8_t pad : pads) {
      std::vector<uint8_t> buf(len + 64, pad);
      memcpy(buf.data(), raw.data(), len);
      std::vector<uint32_t> idx(len + 16 + 8, 0);
      std::vector<uint64_t> bsmask(len / 64 + 2, 0);
      std::vector<uint64_t> tape(2 * len + 64, 0);
      std::vector<uint8_t> strbuf(3 * len + 64, 0);
      int64_t nw = parse_k3_combined(buf.data(), len, idx.data(), bsmask.data(), tape.data(), strbuf.data(), tables);
      bool k3_ok = nw > 0;
      if (sj_ok != k3_ok) {
        fprintf(stderr, "PAD MISMATCH on '%s' pad=0x%02x: k3=%s sj=%s\n",
                trunc, pad, k3_ok ? "OK" : "ERR", sj_ok ? "OK" : "ERR");
        bad++;
      } else if (sj_ok) {
        if (!verify_dom_exact(raw, tape.data(), nw, strbuf.data(), dp.doc)) bad++;
      }
    }
  }
  printf("domtest: %zu/%zu cases (+ 136 pad-sweep checks) passed bit-for-bit against simdjson::dom::parser!\n",
         cases.size() - (size_t)bad, cases.size());
  return bad ? 1 : 0;
}

static int domcheck(const char *listfile) {
  const uint8_t *tables = s2_tables(true);
  std::ifstream list(listfile);
  if (!list) { fprintf(stderr, "cannot open %s\n", listfile); return 2; }
  std::string path;
  size_t total = 0, accepted = 0, rejected = 0, bad = 0, bom_diff = 0, depth_diff = 0;
  simdjson::dom::parser dp;
  while (std::getline(list, path)) {
    if (path.empty()) continue;
    total++;
    std::string raw = read_file(path);
    size_t len = raw.size();
    std::vector<uint8_t> buf(len + 64, ' ');
    if (len) memcpy(buf.data(), raw.data(), len);
    std::vector<uint32_t> idx(len + 16 + 8, 0);
    std::vector<uint64_t> bsmask(len / 64 + 2, 0);
    std::vector<uint64_t> tape(2 * len + 64, 0);
    std::vector<uint8_t> strbuf(3 * len + 64, 0);

    int64_t nw = parse_k3_combined(buf.data(), len, idx.data(), bsmask.data(),
                                   tape.data(), strbuf.data(), tables);
    simdjson::padded_string ps(raw);
    auto sr = dp.parse(ps);
    bool sj_ok = (sr.error() == simdjson::SUCCESS);
    bool k3_ok = (nw > 0);
    if (sj_ok != k3_ok) {
      if (sj_ok && len >= 3 && (uint8_t)raw[0] == 0xef && (uint8_t)raw[1] == 0xbb && (uint8_t)raw[2] == 0xbf) {
        bom_diff++;
        continue;
      }
      if (!sj_ok && sr.error() == simdjson::DEPTH_ERROR) {
        depth_diff++;
        continue;
      }
      if (bad < 25) {
        fprintf(stderr, "VERDICT MISMATCH [%zu] %s: k3=%s (nw=%lld) sj=%s (err=%d) sample=%.80s\n",
                total, path.c_str(), k3_ok ? "OK" : "ERR", (long long)nw,
                sj_ok ? "OK" : "ERR", (int)sr.error(), raw.c_str());
      }
      bad++;
    } else if (sj_ok) {
      accepted++;
      if (!verify_dom_exact(path, tape.data(), nw, strbuf.data(), dp.doc)) {
        if (bad < 25) fprintf(stderr, "  sample=%.120s\n", raw.c_str());
        bad++;
      }
    } else {
      rejected++;
    }
  }
  printf("domcheck: total=%zu accepted=%zu rejected=%zu bom_diff=%zu depth_diff=%zu MISMATCH=%zu\n",
         total, accepted, rejected, bom_diff, depth_diff, bad);
  return bad ? 1 : 0;
}

static volatile uint64_t g_bench_sink = 0;

static std::vector<std::pair<std::string, std::string>> load_bench_inputs(const char *dir, bool include_synth,
                                                                          bool all_files = false) {
  std::vector<std::pair<std::string, std::string>> inputs;
  if (include_synth) {
    inputs.push_back({"synthetic_4MB", make_synthetic_json(4 << 20)});
    inputs.push_back({"dense_4MB", make_dense_json(4 << 20)});
    inputs.push_back({"utf8_heavy_4MB", make_utf8_json(4 << 20)});
  }
  for (const char *f : {"twitter", "citm_catalog", "canada", "github_events", "update-center", "gsoc-2018",
                        "marine_ik", "mesh", "numbers", "random"}) {
    std::string s = read_file(std::string(dir) + "/" + f + ".json");
    if (!s.empty()) inputs.push_back({f, s});
  }
  if (all_files) {   // every other *.json in the directory (held-out inputs), in name order
    std::vector<std::string> extra;
    for (auto &e : std::filesystem::directory_iterator(dir)) {
      if (e.path().extension() != ".json") continue;
      std::string stem = e.path().stem().string();
      bool have = false;
      for (auto &in : inputs) have |= in.first == stem;
      if (!have) extra.push_back(stem);
    }
    std::sort(extra.begin(), extra.end());
    for (auto &stem : extra) {
      std::string s = read_file(std::string(dir) + "/" + stem + ".json");
      if (!s.empty()) inputs.push_back({stem.substr(0, 15), s});
    }
  }
  return inputs;
}

static int fair(int iters, const char *dir) {
  auto inputs = load_bench_inputs(dir, false, true);
  const uint8_t *tables = s2_tables(true);
  const int warmup = 5;
  const double min_secs = getenv("S2_MIN_SECS") ? atof(getenv("S2_MIN_SECS")) : 0.4;
  bool all_ok = true;

  printf("=== 1-for-1 DOM Parity Benchmark (interleaved median of >= %d rounds and >= %.1f s per phase, GB/s) ===\n", iters, min_secs);
  printf("  k3 produces the EXACT bit-for-bit tape & string_buf as simdjson::dom::parser (memcmp == 0)\n\n");
  printf("Part A: Parse-Only (full DOM tape + all strings copied + all IEEE-754 doubles parsed)\n");
  printf("%-15s %6s | %10s | %10s %7s | %7s %6s %6s | %8s |\n",
         "input", "MB", "sj DOM", "k3 DOM", "xDOM", "x(best)", "IQR", "rounds", "memcmp");

  struct WalkRow {
    std::string name;
    double mb;
    double gb_dom, gb_domflat, gb_od, gb_k3;
    bool ok;
  };
  std::vector<WalkRow> walk_rows;

  for (auto &in : inputs) {
    size_t len = in.second.size();
    double gb = (double)len / 1e9;
    std::vector<uint8_t> buf(len + 64, ' ');
    memcpy(buf.data(), in.second.data(), len);
    std::vector<uint32_t> idx(len + 16 + 8, 0);
    std::vector<uint64_t> bsmask(len / 64 + 2, 0);
    std::vector<uint64_t> tape(2 * len + 64, 0);
    std::vector<uint8_t> strbuf(3 * len + 64, 0);

    simdjson::padded_string ps(in.second);
    simdjson::dom::parser dp;
    simdjson::ondemand::parser op;

    // Verify 100% bit-for-bit tape + strbuf equality AND walk checksum equality before timing
    WalkSum chk_dom{}, chk_od{}, chk_k3{};
    {
      auto r = dp.parse(ps);
      if (r.error()) abort();
      walk_dom(r.value(), chk_dom);
    }
    {
      auto r = op.iterate(ps);
      if (r.error()) abort();
      walk_od(r.value(), chk_od);
    }
    int64_t chk_nw = parse_k3_combined(buf.data(), len, idx.data(), bsmask.data(), tape.data(), strbuf.data(), tables);
    bool exact_ok = (chk_nw > 0) && verify_dom_exact(in.first, tape.data(), chk_nw, strbuf.data(), dp.doc);
    WalkSum chk_flat{};
    bool walk_ok = exact_ok && walk_k3(buf.data(), strbuf.data(), tape.data(), chk_nw, chk_k3) &&
                   walk_k3(nullptr, dp.doc.string_buf.get(), dp.doc.tape.get(), chk_nw, chk_flat) &&
                   (chk_dom == chk_od) && (chk_dom == chk_k3) && (chk_dom == chk_flat);
    if (!exact_ok || !walk_ok) all_ok = false;

    // Interleaved Part A timing (1-for-1 DOM parse)
    std::vector<double> t_dom, t_k3;
    t_dom.reserve(iters); t_k3.reserve(iters);
    // At least `iters` rounds AND at least min_secs of wall time per phase: a 60 KB file otherwise
    // gets a ~2 ms measurement window, and one scheduler hiccup spoils every sample in it.
    auto phase_start = std::chrono::steady_clock::now();
    auto budget_left = [&] {
      return std::chrono::duration<double>(std::chrono::steady_clock::now() - phase_start).count() < min_secs;
    };
    for (int r = -warmup; r < iters || budget_left(); r++) {
      double d0 = time_once([&] {
        auto res = dp.parse(ps);
        if (res.error()) abort();
        g_bench_sink ^= (uint64_t)res.value().type();
      });
      double d1 = time_once([&] {
        int64_t nw = parse_k3_combined(buf.data(), len, idx.data(), bsmask.data(), tape.data(), strbuf.data(), tables);
        if (nw <= 0) abort();
        g_bench_sink ^= (uint64_t)nw;
      });
      if (r >= 0) {
        t_dom.push_back(d0); t_k3.push_back(d1);
      }
    }
    double m_dom = median_seconds(t_dom), m_k3 = median_seconds(t_k3);
    // Dispersion: ratio of best (minimum) times, and the wider of the two interquartile ranges.
    auto quart = [](std::vector<double> v, double q) { std::sort(v.begin(), v.end()); return v[(size_t)(q * (v.size() - 1))]; };
    double iqr = std::max((quart(t_dom, .75) - quart(t_dom, .25)) / m_dom, (quart(t_k3, .75) - quart(t_k3, .25)) / m_k3);
    printf("%-15s %6.2f | %10.2f | %10.2f %6.2fx | %6.2fx %5.1f%% %6zu | %8s |\n",
           in.first.c_str(), len / 1048576.0, gb / m_dom,
           gb / m_k3, m_dom / m_k3, quart(t_dom, 0) / quart(t_k3, 0), 100 * iqr, t_dom.size(),
           exact_ok ? "EXACT" : "DIFF!");

    // Interleaved Part B timing (parse + full walk)
    std::vector<double> w_dom, w_od, w_k3, w_flat;
    w_dom.reserve(iters); w_od.reserve(iters); w_k3.reserve(iters); w_flat.reserve(iters);
    phase_start = std::chrono::steady_clock::now();
    for (int r = -warmup; r < iters || budget_left(); r++) {
      double d0 = time_once([&] {
        auto res = dp.parse(ps);
        if (res.error()) abort();
        WalkSum s{};
        walk_dom(res.value(), s);
        g_bench_sink ^= s.mix();
      });
      double d1 = time_once([&] {
        auto res = op.iterate(ps);
        if (res.error()) abort();
        WalkSum s{};
        walk_od(res.value(), s);
        g_bench_sink ^= s.mix();
      });
      double d2 = time_once([&] {
        int64_t nw = parse_k3_combined(buf.data(), len, idx.data(), bsmask.data(), tape.data(), strbuf.data(), tables);
        if (nw <= 0) abort();
        WalkSum s{};
        if (!walk_k3(buf.data(), strbuf.data(), tape.data(), nw, s)) abort();
        g_bench_sink ^= s.mix();
      });
      // The tapes are bit-identical, so the SAME flat walker runs over simdjson's own document:
      // this isolates the parser from the cost of the dom::element API.
      double d3 = time_once([&] {
        auto res = dp.parse(ps);
        if (res.error()) abort();
        WalkSum s{};
        const uint64_t *st = dp.doc.tape.get();
        if (!walk_k3(nullptr, dp.doc.string_buf.get(), st, (int64_t)(st[0] & 0x00ffffffffffffffull), s)) abort();
        g_bench_sink ^= s.mix();
      });
      if (r >= 0) {
        w_dom.push_back(d0); w_od.push_back(d1); w_k3.push_back(d2); w_flat.push_back(d3);
      }
    }
    double mw_dom = median_seconds(w_dom), mw_od = median_seconds(w_od), mw_k3 = median_seconds(w_k3);
    walk_rows.push_back({in.first, len / 1048576.0, gb / mw_dom, gb / median_seconds(w_flat), gb / mw_od,
                         gb / mw_k3, walk_ok});
  }

  printf("\nPart B: End-to-End Parse + Full Document Walk (same checksum verified across all 4)\n");
  printf("  sj+flat / k3+flat use the IDENTICAL tape walker (apples to apples); sj API / sj OD use simdjson's API\n");
  printf("%-15s %6s | %8s %8s | %8s %8s | %8s %8s %7s |\n",
         "input", "MB", "sj API", "sj OD", "sj+flat", "k3+flat", "x sjflat", "x sj API", "x sj OD");
  for (auto &r : walk_rows) {
    printf("%-15s %6.2f | %8.2f %8.2f | %8.2f %8.2f | %7.2fx %7.2fx %6.2fx%s|\n",
           r.name.c_str(), r.mb, r.gb_dom, r.gb_od, r.gb_domflat, r.gb_k3,
           r.gb_k3 / r.gb_domflat, r.gb_k3 / r.gb_dom, r.gb_k3 / r.gb_od, r.ok ? " " : "!");
  }
  return all_ok ? 0 : 1;
}

static int bench(int iters, const char *dir) {
  auto inputs = load_bench_inputs(dir, getenv("S2_NO_SYNTH") == nullptr, true);
  printf("%-16s %7s %6s | %9s %9s |", "input", "MB", "B/tok", "sj DOM", "sj st1");
  printf(" %8s %8s |", "st1 verf", "st1x");
  for (size_t c = 0; c < n_cands; c++) printf(" %10s %9s %6s |", cands[c].name, "total", "x DOM");
  printf("   (median GB/s, interleaved)\n");
  bool all_ok = true;
  const int warmup = 3;
  for (auto &in : inputs) {
    Doc d;
    d.name = in.first;
    prepare(d, in.second, ' ');
    double gb = (double)d.len / 1e9;
    simdjson::padded_string ps(in.second);
    simdjson::dom::parser dp;
    simdjson::ondemand::parser op;
    std::vector<uint32_t> tmp(d.len + 16 + 8);
    std::vector<uint64_t> tmpb(d.len / 64 + 2);

    auto sj_res = dp.parse(ps);
    if (sj_res.error()) abort();
    std::string ref;
    std::vector<bool> cand_ok(n_cands, true);
    for (size_t c = 0; c < n_cands; c++) {
      if (cands[c].fmt == 2) {
        int64_t nw = run(cands[c], d);
        cand_ok[c] = (nw > 0) && verify_dom_exact(d.name, d.tape.data(), nw, d.strbuf.data(), dp.doc);
      } else {
        std::string v = verdict(cands[c], d);
        if (c == 0) ref = v;
        cand_ok[c] = (v == ref) && v[0] != 'R';
      }
      all_ok &= cand_ok[c];
    }
    all_ok &= d.s1x_ok;

    std::vector<double> t_dom, t_sj1, t_s1v, t_s1;
    std::vector<std::vector<double>> t_s2(n_cands), t_tot(n_cands);
    for (int r = -warmup; r < iters; r++) {
      double d_dom = time_once([&] { auto res = dp.parse(ps); if (res.error()) abort(); });
      double d_sj1 = time_once([&] { auto res = op.iterate(ps); if (res.error()) abort(); });
      double d_s1v = time_once([&] { simdjson_stage1(d.buf.data(), d.len, tmp.data()); });
      double d_s1 = time_once([&] {
        uint64_t extra[2] = {(uint64_t)tmpb.data(), 0};
        simdjson_stage1x(d.buf.data(), d.len, tmp.data(), g_lut, extra);
      });
      if (r >= 0) {
        t_dom.push_back(d_dom); t_sj1.push_back(d_sj1); t_s1v.push_back(d_s1v); t_s1.push_back(d_s1);
      }
      for (size_t c = 0; c < n_cands; c++) {
        double d_c2 = time_once([&] { run(cands[c], d); });
        double d_ct = d_c2 + d_s1;
        if (cands[c].fmt) {
          d_ct = time_once([&] {
            S1Ext live = d.ext;
            live.ext2[0] = (uint64_t)tmpb.data();
            live.ext2[1] = 0;
            int64_t n = simdjson_stage1x(d.buf.data(), d.len, tmp.data(), g_lut, live.ext2);
            if (n <= 0) abort();
            live.idxq = tmp.data();
            live.n_idxq = (size_t)n;
            live.ctrl_in_string = false;
            cands[c].fn(d.buf.data(), d.len, d.idx.data(), d.n, d.tape.data(), d.strbuf.data(), &live);
          });
        }
        if (r >= 0) {
          t_s2[c].push_back(d_c2);
          t_tot[c].push_back(d_ct);
        }
      }
    }
    double m_dom = median_seconds(t_dom), m_sj1 = median_seconds(t_sj1),
           m_s1v = median_seconds(t_s1v), m_s1 = median_seconds(t_s1);
    printf("%-16s %7.2f %6.2f | %9.2f %9.2f | %8.2f %8.2f |", d.name.c_str(), d.len / 1048576.0,
           (double)d.len / (double)(d.n ? d.n : 1), gb / m_dom, gb / m_sj1, gb / m_s1v, gb / m_s1);
    for (size_t c = 0; c < n_cands; c++) {
      double m2 = median_seconds(t_s2[c]), mt = median_seconds(t_tot[c]);
      printf(" %10.2f %9.2f %5.2fx%s|", gb / m2, gb / mt, m_dom / mt, cand_ok[c] ? " " : "!");
    }
    printf("\n");
  }
  if (!all_ok) printf("!! some candidate rejected an input or disagreed with %s\n", cands[0].name);
  return all_ok ? 0 : 1;
}

static int check(const char *listfile, const char *cand) {
  const S2Cand *c = nullptr;
  for (size_t k = 0; k < n_cands; k++) if (!strcmp(cands[k].name, cand)) c = &cands[k];
  if (!c) { fprintf(stderr, "no candidate %s\n", cand); return 2; }
  std::ifstream list(listfile);
  std::string path;
  uint8_t pad = 0;
  static const uint8_t pads[] = {' ', '9', '"', 'e', ']', 0, '.', '\\', ',', '[', '{', '-', 't', ':', '}', '0', 0xff};
  while (std::getline(list, path)) {
    if (path.empty()) continue;
    Doc d;
    prepare(d, read_file(path), pads[pad++ % sizeof(pads)]);   // adversarial padding bytes
    std::cout << (d.s1x_ok ? verdict(*c, d) : std::string("X stage1x mismatch")) << "\n";
  }
  return 0;
}

// Strings at the one-word length limit and beyond: the candidate must agree with a direct rendering.
static int longstr(const char *cand) {
  const S2Cand *c = nullptr;
  for (size_t k = 0; k < n_cands; k++) if (!strcmp(cands[k].name, cand)) c = &cands[k];
  if (!c) { fprintf(stderr, "no candidate %s\n", cand); return 2; }
  int bad = 0;
  for (size_t plain : {(size_t)(1 << 24) - 3, (size_t)(1 << 24) - 2, (size_t)(1 << 24) - 1, (size_t)(1 << 24), (size_t)(1 << 24) + 77})
    for (int esc = 0; esc < 2; esc++) {
      // ["<plain bytes>", "k", {"<plain bytes with an escape in front if esc>": 1}]
      std::string body(plain, 'x'), raw = "[\"";
      for (size_t k = 0; k < body.size(); k += 4099) body[k] = (char)('a' + k % 23);
      raw += body; raw += "\",\"k\",{\"";
      if (esc) raw += "\\n";
      raw += body; raw += "\":1}]";
      std::string want = "A [";
      hex((const uint8_t *)body.data(), body.size(), want);
      want += ",\"6b\",{";
      std::string key = (esc ? std::string("\n") : std::string()) + body;
      hex((const uint8_t *)key.data(), key.size(), want);
      want += ":#+1e0}]";
      Doc d;
      d.name = "longstr";
      prepare(d, raw, ' ');
      std::string got = d.s1x_ok ? verdict(*c, d) : std::string("X");
      bool ok = got == want;
      printf("plain %zu esc %d: %s\n", plain, esc, ok ? "ok" : "MISMATCH");
      if (!ok) { bad++; printf("  got  %.80s...\n  want %.80s...\n", got.c_str(), want.c_str()); }
    }
  return bad ? 1 : 0;
}

// For scripts/spec/TapeSpecCheck.lean: write each accepted document's tape (little-endian words)
// and string buffer to OUTDIR/<k>.tape, OUTDIR/<k>.strbuf; print "A" or "R" per document.
static int dump(const char *listfile, const char *cand, const char *outdir) {
  const S2Cand *c = nullptr;
  for (size_t k = 0; k < n_cands; k++) if (!strcmp(cands[k].name, cand)) c = &cands[k];
  if (!c) { fprintf(stderr, "no candidate %s\n", cand); return 2; }
  std::ifstream list(listfile);
  std::string path;
  size_t k = 0;
  static const uint8_t pads[] = {' ', '9', '"', 'e', ']', 0, '.', '\\', ',', '[', '{', '-', 't', ':', '}', '0', 0xff};
  while (std::getline(list, path)) {
    if (path.empty()) continue;
    Doc d;
    prepare(d, read_file(path), pads[k % sizeof(pads)]);
    int64_t r = d.s1x_ok ? run(*c, d) : -100;
    if (r == -100) std::cout << "X\n";
    else if (r < 0) std::cout << "R\n";
    else {
      std::ofstream(std::string(outdir) + "/" + std::to_string(k) + ".tape", std::ios::binary)
          .write((const char *)d.tape.data(), (std::streamsize)(8 * r));
      std::ofstream(std::string(outdir) + "/" + std::to_string(k) + ".strbuf", std::ios::binary)
          .write((const char *)d.strbuf.data(), (std::streamsize)d.strbuf.size());
      std::cout << "A\n";
    }
    k++;
  }
  return 0;
}

// Structured differential stress against simdjson::dom: strings of every length 0..70 with one
// special byte at every position (control characters, DEL, space), with and without escapes, as
// array elements / keys / member values / root, followed by whitespace control characters; plus
// random small documents built from a token alphabet (separator and nesting grammar).
static int strtest() {
  const uint8_t *tables = s2_tables(true);
  simdjson::dom::parser dp;
  size_t total = 0, accepted = 0, bad = 0;
  auto one = [&](const std::string &raw) {
    size_t len = raw.size();
    total++;
    std::vector<uint8_t> buf(len + 64, (uint8_t)(total * 37));
    memcpy(buf.data(), raw.data(), len);
    std::vector<uint32_t> idx(len + 16 + 8, 0);
    std::vector<uint64_t> bsmask(len / 64 + 2, 0);
    std::vector<uint64_t> tape(2 * len + 64, 0);
    std::vector<uint8_t> strbuf(3 * len + 64, 0);
    int64_t nw = parse_k3_combined(buf.data(), len, idx.data(), bsmask.data(), tape.data(), strbuf.data(), tables);
    simdjson::padded_string ps(raw);
    auto sr = dp.parse(ps);
    bool sj_ok = sr.error() == simdjson::SUCCESS, k3_ok = nw > 0;
    bool ok = sj_ok == k3_ok && (!sj_ok || verify_dom_exact("strtest", tape.data(), nw, strbuf.data(), dp.doc));
    if (sj_ok) accepted++;
    if (!ok) {
      if (bad < 20) {
        std::string h;
        hex((const uint8_t *)raw.data(), std::min<size_t>(len, 120), h);
        fprintf(stderr, "strtest MISMATCH: k3=%s sj=%s len=%zu hex=%s\n", k3_ok ? "OK" : "ERR", sj_ok ? "OK" : "ERR",
                len, h.c_str());
      }
      bad++;
    }
  };
  static const uint8_t specials[] = {0x00, 0x09, 0x0a, 0x1f, 0x20, 0x7f};
  static const char *escs[] = {"", "\\n", "\\u00e9", "\\\\", "\\\""};
  for (size_t n = 0; n <= 70; n++)
    for (size_t pos = 0; pos <= n; pos++)            // pos == n: no special byte
      for (uint8_t sp : specials) {
        if (pos == n && sp != 0x20) continue;
        for (int e = 0; e < 5; e++)
          for (int where = 0; where < (e ? 3 : 1); where++) {
            std::string body(n, 'a');
            for (size_t k = 0; k < n; k++) body[k] = (char)('a' + k % 26);
            if (pos < n) body[pos] = (char)sp;
            if (e) {
              size_t at = where == 0 ? 0 : where == 1 ? n / 2 : n;
              body.insert(at, escs[e]);
            }
            std::string q = "\"" + body + "\"";
            switch ((n + pos + e + where) % 5) {
              case 0: one("[" + q + "\n,\t" + q + "\r\n]"); break;
              case 1: one("{" + q + "\n:\t1,\"k\":" + q + "\n}"); break;
              case 2: one(q); break;
              case 3: one("[[" + q + "],{\"a\":" + q + "},\"z\"]\n"); break;
              default: one("{\"a\":[" + q + "," + q + "],\n" + q + ":null}"); break;
            }
          }
      }
  // random token soup: exercises commas, colons, nesting and whitespace in every arrangement
  static const char *toks[] = {"[", "]", "{", "}", ",", ":", "\"a\"", "\"\"", "1", "-2.5", "true", "null", " ", "\n",
                               "\"k\":", "[]", "{}", "1e3", "\"x\\ny\"", ",", ":", "[", "]", "{", "}"};
  uint64_t rng = 0x9e3779b97f4a7c15ull;
  auto next_rng = [&]() { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; };
  for (int it = 0; it < 400000; it++) {
    std::string raw;
    int nt = 1 + (int)(next_rng() % 12);
    for (int k = 0; k < nt; k++) raw += toks[next_rng() % (sizeof(toks) / sizeof(toks[0]))];
    one(raw);
  }
  // valid-by-construction random documents, mutated by one byte edit half the time
  std::function<void(std::string &, int)> gen = [&](std::string &o, int depth) {
    static const char *ws[] = {"", "", "", " ", "\n  ", "\t"};
    auto w = [&]() { o += ws[next_rng() % 6]; };
    uint64_t r = next_rng() % (depth > 3 ? 6 : 9);
    switch (r) {
      case 0: o += std::to_string((int64_t)(next_rng() % 2000000) - 1000000); break;
      case 1: o += std::to_string((double)(int64_t)(next_rng() % 2000000) / 1000.0); break;
      case 2: o += "\"" + std::string(next_rng() % 40, 's') + "\""; break;
      case 3: o += (next_rng() & 1) ? "true" : "false"; break;
      case 4: o += "null"; break;
      case 5: o += "\"e\\u0041\\t" + std::string(next_rng() % 5, 'q') + "\""; break;
      case 6: case 7: {
        o += '['; w();
        int n = (int)(next_rng() % 5);
        for (int k = 0; k < n; k++) { if (k) { o += ','; w(); } gen(o, depth + 1); w(); }
        o += ']';
        break;
      }
      default: {
        o += '{'; w();
        int n = (int)(next_rng() % 5);
        for (int k = 0; k < n; k++) {
          if (k) { o += ','; w(); }
          o += "\"k" + std::to_string(k) + "\""; w(); o += ':'; w(); gen(o, depth + 1); w();
        }
        o += '}';
        break;
      }
    }
  };
  static const char muts[] = ",:[]{}\" \n\\0-.e\x01t";
  for (int it = 0; it < 200000; it++) {
    std::string raw;
    gen(raw, 0);
    if (it & 1) {
      size_t at = next_rng() % (raw.size() + 1);
      char c = muts[next_rng() % (sizeof(muts) - 1)];
      switch (next_rng() % 3) {
        case 0: raw.insert(at, 1, c); break;
        case 1: if (at < raw.size()) raw[at] = c; break;
        default: if (at < raw.size()) raw.erase(at, 1); break;
      }
    }
    one(raw);
  }
  printf("strtest: total=%zu accepted=%zu MISMATCH=%zu\n", total, accepted, bad);
  return bad ? 1 : 0;
}

int main(int argc, char **argv) {
  simdjson_stage1_init_lut(g_lut);
  if (argc >= 2 && !strcmp(argv[1], "strtest")) return strtest();
  if (argc >= 5 && !strcmp(argv[1], "dump")) return dump(argv[2], argv[3], argv[4]);
  if (argc >= 3 && !strcmp(argv[1], "longstr")) return longstr(argv[2]);
  if (argc >= 4 && !strcmp(argv[1], "check")) return check(argv[2], argv[3]);
  if (argc >= 2 && !strcmp(argv[1], "domtest")) return domtest();
  if (argc >= 3 && !strcmp(argv[1], "domcheck")) return domcheck(argv[2]);
  if (argc >= 2 && !strcmp(argv[1], "fair"))
    return fair(argc >= 3 ? atoi(argv[2]) : 40, argc >= 4 ? argv[3] : "build/jsonexamples");
  if (argc >= 2 && !strcmp(argv[1], "bench"))
    return bench(argc >= 3 ? atoi(argv[2]) : 30, argc >= 4 ? argv[3] : "build/jsonexamples");
  fprintf(stderr, "usage: s2lab fair [iters] [dir] | bench [iters] [dir] | check LISTFILE CAND | domtest | strtest | domcheck LISTFILE\n");
  return 2;
}
