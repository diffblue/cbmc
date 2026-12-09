#include <assert.h>
#include <math.h>
#include <stdint.h>

union float_bits
{
  float f;
  uint32_t u;
};

int main()
{
  float x;
  __CPROVER_assume(x == x); // NaN has no sign in the SMT-LIB FPA theory

  union float_bits a = {x};
  assert(((a.u >> 31) != 0) == (signbit(x) != 0));
  assert((signbit(x) != 0) == (x < 0 || (x == 0 && 1 / x < 0)));

  return 0;
}
