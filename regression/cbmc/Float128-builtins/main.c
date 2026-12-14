#include <assert.h>

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of x87 extended precision, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);

  assert(__CPROVER_isfinitef128(x));
  assert(!__CPROVER_isinff128(x));
  assert(__CPROVER_isnormalf128(x));
  assert(!__CPROVER_isnanf128(x));
  assert(__CPROVER_signf128(-x) && !__CPROVER_signf128(x));
  assert(__CPROVER_isinff128(__CPROVER_inff128()));
  assert(__builtin_inff128() == __CPROVER_inff128());
  assert(__builtin_huge_valf128() == __CPROVER_inff128());
  assert(__builtin_isinf(__builtin_inff128()));

  assert(__CPROVER_fabsf128(-x) == x);
  // rounding upward
  assert(__CPROVER_round_to_integralf128(x, 2) == 2);
  // x * x - 1 is 2^-99 + 2^-200, which only the fused operation keeps
  assert(__CPROVER_fmaf128(x, x, -1) != x * x - 1);
  return 0;
}
