#include <assert.h>

__CPROVER_Float128 nextUpf128(__CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);
  // the largest binary128 value, (2 - 2^-112) * 2^16383, which rounds to
  // infinity in the x87 extended format, the long double of x86
  __CPROVER_Float128 p = (__CPROVER_Float128)0x1p1000;
  p = p * p * p * p; // 2^4000
  p = p * p * p * p; // 2^16000
  __CPROVER_Float128 max =
    (2 - (__CPROVER_Float128)0x1p-112) * p * (__CPROVER_Float128)0x1p383;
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

  // the distance from 1 to the next value is 2^-112 in binary128, but 2^-63
  // in the x87 extended format
  __CPROVER_Float128 ulp = (__CPROVER_Float128)0x1p-112;
  assert(nextUpf128(1) == 1 + ulp);
  assert(nextUpf128(x) == x + ulp);
  assert(nextUpf128(-x) == -x + ulp);
  assert(nextUpf128(-1) == -1 + ulp / 2);
  assert(nextUpf128(0) == tiny);
  assert(nextUpf128(-(__CPROVER_Float128)0.0) == tiny);
  assert(nextUpf128(-tiny) == 0 && __CPROVER_signf128(nextUpf128(-tiny)));
  assert(nextUpf128(max) == inf);
  assert(nextUpf128(-inf) == -max);
  assert(nextUpf128(inf) == inf);
  assert(__CPROVER_isnanf128(nextUpf128(nan)));
  return 0;
}
