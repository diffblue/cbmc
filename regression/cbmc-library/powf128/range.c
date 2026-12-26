#include <assert.h>
#include <math.h>

__CPROVER_Float128 powf128(__CPROVER_Float128, __CPROVER_Float128);
int main()
{
  // a negative x raised to an integer y has the sign of x if y is odd
  __CPROVER_Float128 four = powf128((__CPROVER_Float128)-2, 2);
  assert(four > 3.999 && four < 4.345);
  __CPROVER_Float128 minus_eight = powf128((__CPROVER_Float128)-2, 3);
  assert(minus_eight < -7.99 && minus_eight > -10.1);
  // beyond the range of the format, the result underflows or overflows
  __CPROVER_Float128 small =
    (__CPROVER_Float128)0x1p-1000 * (__CPROVER_Float128)0x1p-1000 *
    (__CPROVER_Float128)0x1p-1000 * (__CPROVER_Float128)0x1p-1000 *
    (__CPROVER_Float128)0x1p-1000 * (__CPROVER_Float128)0x1p-1000 *
    (__CPROVER_Float128)0x1p-1000 * (__CPROVER_Float128)0x1p-1000 *
    (__CPROVER_Float128)0x1p-1000 * (__CPROVER_Float128)0x1p-1000;
  assert(powf128(small, 2) == 0);
  // near the least normal number, the result is not negative or NaN
  __CPROVER_Float128 tiny = powf128(2, -16382.5);
  assert(tiny >= 0 && tiny < 1);
  return 0;
}
