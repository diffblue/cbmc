#include <assert.h>

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of the x87 extended format, the long double of x86
  __CPROVER_Float128 x =
    1 + (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  assert(x != 1);
  __CPROVER_Float128 nan;
  __CPROVER_assume(__CPROVER_isnanf128(nan));

  assert(__builtin_copysignf128(x, -1) == -x);
  assert(__builtin_copysignf128(-x, 1) == x);
  assert(__builtin_copysignf128(x, -(__CPROVER_Float128)0.0) == -x);
  assert(__builtin_copysignf128(-x, (__CPROVER_Float128)0.0) == x);
  assert(__CPROVER_isnanf128(__builtin_copysignf128(nan, -1)));
  assert(__CPROVER_signf128(__builtin_copysignf128(nan, -1)));
  assert(!__CPROVER_signf128(__builtin_copysignf128(nan, 1)));
  return 0;
}
