#include <assert.h>

__CPROVER_Float128 fminf128(__CPROVER_Float128, __CPROVER_Float128);

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);

  assert(fminf128(x, 1) == 1);
  assert(fminf128(1, x) == 1);
  assert(fminf128(-x, -1) == -x);

  __CPROVER_Float128 d1, d2;
  __CPROVER_assume(!__CPROVER_isnanf128(d1) || !__CPROVER_isnanf128(d2));
  __CPROVER_Float128 r = fminf128(d1, d2);
  assert(!__CPROVER_isnanf128(d1) || r == d2);
  assert(!__CPROVER_isnanf128(d2) || r == d1);
  assert(
    __CPROVER_isnanf128(d1) || __CPROVER_isnanf128(d2) ||
    (d1 < d2 ? r == d1 : r == d2));
  return 0;
}
