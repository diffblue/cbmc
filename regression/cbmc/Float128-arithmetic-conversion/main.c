#include <assert.h>

int main(void)
{
  // 1 + 2^-100 is a binary128 value, but rounds to 1 in the 64-bit
  // significand of x87 extended precision, the long double of x86
  __CPROVER_Float128 tiny =
    (__CPROVER_Float128)0x1p-50 * (__CPROVER_Float128)0x1p-50;
  __CPROVER_Float128 x = 1 + tiny;
  assert(x != 1);
  assert(x - 1 == tiny);

  // _Float128 represents all long double values: their sum is _Float128
  long double one = 1;
  assert(one + tiny != 1);
  assert(sizeof(one + tiny) == sizeof(__CPROVER_Float128));
  return 0;
}
