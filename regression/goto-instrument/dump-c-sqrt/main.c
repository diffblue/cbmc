// Declare the functions rather than including math.h, which on Windows defines
// sqrtl as an inline function calling sqrt.
float sqrtf(float);
long double sqrtl(long double);

int main(void)
{
  float x = 4.0f;
  __CPROVER_assert(sqrtf(x) == 2.0f, "sqrtf");

  long double y = 4.0L;
  __CPROVER_assert(sqrtl(y) == 2.0L, "sqrtl");

  return 0;
}
