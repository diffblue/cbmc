#include <assert.h>

unsigned _BitInt(100) big = 1267650600228229401496703205375uwb; // 2^100 - 1

_BitInt(4) add(_BitInt(4) a, _BitInt(4) b)
{
  return a + b;
}

int main(void)
{
  _BitInt(4) x = 7;
  assert(add(x, -1) == 6);
  assert((_BitInt(4))17 == 1);
  assert(big + 1 == 0);
  assert(sizeof(_BitInt(33)) == 8);
  return 0;
}
