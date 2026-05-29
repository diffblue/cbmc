// Test case for bug fix: inf / inf SHOULD trigger --nan-check failure
// According to IEEE 754-2019, inf/inf produces NaN

#include <assert.h>
#include <math.h>

int main(void)
{
  // Ensure infinity / infinity produces NaN and triggers nan-check; all
  // operands are named locals, so that the property text is the same on all
  // platforms
  float pinf = INFINITY;
  float ninf = -INFINITY;

  float result1 = pinf / pinf;
  assert(isnan(result1));

  float result2 = ninf / pinf;
  assert(isnan(result2));

  float result3 = pinf / ninf;
  assert(isnan(result3));

  float result4 = ninf / ninf;
  assert(isnan(result4));

  return 0;
}
