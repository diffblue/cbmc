#include <assert.h>

__CPROVER_Float128 nanf128(const char *);

int main(void)
{
  __CPROVER_Float128 n = nanf128("");
  assert(__CPROVER_isnanf128(n));
  assert(n != n);

  union
  {
    __CPROVER_Float128 f;
    __CPROVER_bitvector[128] bv;
  } u = {n};
  // a quiet NaN: the sign bit is clear, and the 15 exponent bits and the
  // most significant of the 112 fraction bits are set
  assert(u.bv >> 111 == 0xffff);
  return 0;
}
