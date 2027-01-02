#include <assert.h>
#ifdef _WIN32
#  define _USE_MATH_DEFINES
#endif
#include <math.h>

int __fpclassifyf128(__CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);
  // 2^-16494, the least positive binary128 value, which is below the least
  // positive value of the x87 extended format, 2^-16445
  __CPROVER_Float128 q = (__CPROVER_Float128)0x1p-1000;
  q = q * q * q * q; // 2^-4000
  q = q * q * q * q; // 2^-16000
  __CPROVER_Float128 tiny = q * (__CPROVER_Float128)0x1p-494;
  assert(tiny != 0 && tiny / 2 == 0);
  __CPROVER_Float128 inf = __CPROVER_inff128();
  __CPROVER_Float128 nan;
  __CPROVER_assume(__CPROVER_isnanf128(nan));

  assert(__fpclassifyf128(tiny) == FP_SUBNORMAL);
  assert(__fpclassifyf128(-tiny) == FP_SUBNORMAL);
  assert(__fpclassifyf128(x) == FP_NORMAL);
  assert(__fpclassifyf128(-(__CPROVER_Float128)0.0) == FP_ZERO);
  assert(__fpclassifyf128(inf) == FP_INFINITE);
  assert(__fpclassifyf128(nan) == FP_NAN);
  return 0;
}
