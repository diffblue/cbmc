#include <assert.h>

#if defined(__aarch64__) && defined(__GNUC__) && !defined(__clang__)
#  include <arm_neon.h>

int main()
{
  // GCC implements vcombine and (before GCC 15) vget_low/vget_high with
  // built-in functions, and GCC 13 and later declare vreinterpret (and GCC 15
  // and later vget_low/vget_high) only when processing arm_neon.h's pragma.
  // The vget_lane and vset_lane intrinsics check their lane with
  // __builtin_aarch64_im_lane_boundsi.
  uint8x8_t l = {1, 2, 3, 4, 5, 6, 7, 8};
  uint8x8_t h = {9, 10, 11, 12, 13, 14, 15, 16};
  uint8x16_t a = vcombine_u8(l, h);
  assert(a[0] == 1 && a[15] == 16);
  assert(vgetq_lane_u8(a, 0) == 1 && vgetq_lane_u8(a, 15) == 16);
  assert(vget_lane_u8(vset_lane_u8(42, l, 7), 7) == 42);

  uint8x8_t lo = vget_low_u8(a);
  uint8x8_t hi = vget_high_u8(a);
  assert(lo[7] == 8 && hi[0] == 9);

  int64x1_t s1 = {1};
  int64x1_t s2 = {-2};
  int64x2_t c = vcombine_s64(s1, s2);
  assert(c[1] == -2);
  assert(vget_high_s64(c)[0] == -2);

  float64x1_t d1 = {0.5};
  float64x1_t d2 = {-4.0};
  float64x2_t d = vcombine_f64(d1, d2);
  assert(d[0] == 0.5 && vget_high_f64(d)[0] == -4.0);

  // nondeterministic lanes
  uint16x8_t x;
  uint16x4_t y;
  assert(vget_high_u16(x)[1] == x[5]);
  assert(vcombine_u16(vget_low_u16(x), y)[6] == y[2]);

#  if __GNUC__ >= 13
  // GCC 12 and earlier define vreinterpret as casts between vector types,
  // which the SMT back ends do not support when the numbers of lanes differ
  uint32x4_t u = vreinterpretq_u32_u8(a);
  assert(u[0] == 0x04030201u);
  assert(u[3] == 0x100f0e0du);

  assert(vreinterpretq_u16_u64(vreinterpretq_u64_u16(x))[7] == x[7]);

  float32x4_t f = vdupq_n_f32(1.0f);
  assert(vreinterpretq_u32_f32(f)[2] == 0x3f800000u);
#  endif

#  if __GNUC__ >= 15
  mfloat8x16_t m = vcombine_mf8(vreinterpret_mf8_u8(h), vreinterpret_mf8_u8(l));
  assert(vreinterpret_u8_mf8(vget_high_mf8(m))[0] == 1);
#  endif

  return 0;
}
#else
int main()
{
  return 0;
}
#endif
