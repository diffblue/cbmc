// The built-in functions that GCC's <arm_neon.h> uses to split and join
// vectors (GCC 12 to 14 call get_low*, get_high*, vget_lo_half* and
// vget_hi_half*, all versions call combine*), and the intrinsics that GCC 13
// (vreinterpret*) and GCC 15 (vget_low_*, vget_high_*, vcombine_mf8) and
// later declare themselves.
#pragma GCC aarch64 "arm_neon.h"
typedef __Int8x8_t int8x8_t;
typedef __Int8x16_t int8x16_t;
typedef __Int64x2_t int64x2_t;
typedef __Uint8x8_t uint8x8_t;
typedef __Uint8x16_t uint8x16_t;
typedef __Uint16x4_t uint16x4_t;
typedef __Uint16x8_t uint16x8_t;
typedef __Uint32x4_t uint32x4_t;
typedef __Uint64x2_t uint64x2_t;
typedef __Float32x4_t float32x4_t;
typedef __Float64x2_t float64x2_t;
typedef __Bfloat16x8_t bfloat16x8_t;
typedef __Mfloat8x16_t mfloat8x16_t;
typedef __Poly128_t poly128_t;

// a function of the program with a name like those of the intrinsics
uint8x8_t vget_low_reversed(uint8x16_t);

int main()
{
  int8x16_t a;
  int8x8_t lo = __builtin_aarch64_get_lowv16qi(a);
  int8x8_t hi = __builtin_aarch64_get_highv16qi(a);
  __CPROVER_assert(lo[0] == a[0] && lo[7] == a[7], "get_low");
  __CPROVER_assert(hi[0] == a[8] && hi[7] == a[15], "get_high");

  int8x16_t c = __builtin_aarch64_combinev8qi(hi, lo);
  __CPROVER_assert(c[0] == a[8] && c[15] == a[7], "combine");

  // a single lane as result or argument
  int64x2_t d;
  __CPROVER_assert(__builtin_aarch64_get_highv2di(d) == d[1], "get_high di");
  int64x2_t e = __builtin_aarch64_combinedi(d[1], -2);
  __CPROVER_assert(e[0] == d[1] && e[1] == -2, "combine di");
  float64x2_t f = __builtin_aarch64_combinedf(0.5, -4.0);
  __CPROVER_assert(__builtin_aarch64_get_lowv2df(f) == 0.5, "get_low df");

  uint16x8_t u;
  bfloat16x8_t b = vreinterpretq_bf16_u16(u);
  __CPROVER_assert(
    vreinterpret_u16_bf16(__builtin_aarch64_vget_hi_halfv8bf(b))[1] == u[5],
    "vget_hi_half");

  // the same bits, also for a floating-point or 128-bit integer operand
  uint8x16_t v = vreinterpretq_u8_s8(a);
  uint32x4_t w = vreinterpretq_u32_u8(v);
  __CPROVER_assert(
    w[1] == (v[4] | v[5] << 8 | v[6] << 16 | (unsigned)v[7] << 24),
    "vreinterpret");
  float32x4_t one = {1.0f, 1.0f, 1.0f, 1.0f};
  __CPROVER_assert(
    vreinterpretq_u32_f32(one)[3] == 0x3f800000u, "vreinterpret float");
  uint64x2_t x = vreinterpretq_u64_u8(v);
  poly128_t p = vreinterpretq_p128_u8(v);
  __CPROVER_assert(
    p == ((poly128_t)x[1] << 64 | x[0]) &&
      vreinterpretq_u8_p128(p)[15] == v[15],
    "vreinterpret p128");

  uint8x8_t vl = vget_low_u8(v);
  uint8x8_t vh = vget_high_u8(v);
  __CPROVER_assert(vl[3] == v[3] && vh[3] == v[11], "vget_low, vget_high");
  mfloat8x16_t m =
    vcombine_mf8(vreinterpret_mf8_u8(vh), vreinterpret_mf8_u8(vl));
  __CPROVER_assert(vreinterpretq_u8_mf8(m)[0] == v[8], "vcombine_mf8");

  // calls functions of the program, even if defined later
  __CPROVER_assert(vget_low_reversed(v)[0] == v[7], "program function");

  return 0;
}

uint8x8_t vget_low_reversed(uint8x16_t v)
{
  uint8x8_t r = {v[7], v[6], v[5], v[4], v[3], v[2], v[1], v[0]};
  return r;
}
