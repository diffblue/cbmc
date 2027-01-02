#include <assert.h>

// Declarations without a prototype: the callees are K&R definitions whose
// parameters have types that change under the default argument promotions.
double h();
short k();

int main(void)
{
  float f = 0.1f;
  assert(h(f) == (double)f);
  short s = -5;
  assert(k(s) == -5);
  return 0;
}

double h(x)
float x;
{
  return x;
}

short k(y)
short y;
{
  return y;
}
