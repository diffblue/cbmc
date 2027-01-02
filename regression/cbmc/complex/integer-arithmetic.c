#include <assert.h>

#ifdef __CPROVER__
int nondet_int(void);
#else
int nondet_int(void)
{
  return -7;
}
#endif

int main(void)
{
#ifdef __GNUC__
  int x = nondet_int(), y = nondet_int();
  if(x < -1000 || x > 1000 || y < -1000 || y > 1000)
    return 0;

  _Complex int z;
  __real__ z = x;
  __imag__ z = y;

  _Complex int h = z / 2;
  assert(__real__ h == x / 2 && __imag__ h == y / 2);

  _Complex int q = z / (1 + 1i);
  assert(__real__ q == (x + y) / 2 && __imag__ q == (y - x) / 2);

  _Complex long l = z;
  assert(__real__ l == x && __imag__ l == y);

  _Complex double d = z;
  assert(__real__ d == x && __imag__ d == y);

  _Complex unsigned u = z;
  assert(__real__ u == (unsigned)x && __imag__ u == (unsigned)y);
#endif

  return 0;
}
