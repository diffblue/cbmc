#include <assert.h>
#include <math.h>

long double nextUpl(long double);

int main(void)
{
  // the models return a NaN that they compute as 0 / 0, which is not an
  // operation of the program that --nan-check checks
  double x = sqrt(-1.0);
  assert(x != x);
  double y = pow(-1.0, 0.5);
  assert(y != y);
  long double n = nanl("");
  assert(__CPROVER_isnanld(nextUpl(n)));
  return 0;
}
