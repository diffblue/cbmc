#include <assert.h>
#include <math.h>

int main()
{
  // just above the threshold of underflow, a subnormal or zero result
  long double tiny = expl(-11356.0l);
  assert(tiny >= 0 && tiny < 0x1p-16380l);
  // at the threshold of overflow, a number, possibly infinite
  long double huge = expl(16384.0l * M_LN2);
  assert(huge == huge && huge > 1);
  return 0;
}
