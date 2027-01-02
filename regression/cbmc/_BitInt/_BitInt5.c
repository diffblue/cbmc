#include <assert.h>

// C23 6.3.1.3: conversions to bit-precise integer types, and the usual
// arithmetic conversions (C23 6.3.1.8) with the ranks of C23 6.3.1.1
_BitInt(64) b = 0;

int main(void)
{
  _BitInt(64) c = (_BitInt(64))0;
  assert(c == 0 && b == 0);

  // conversions keep the value bits only
  assert((int)(_BitInt(4))17 == 1);
  _BitInt(33) x = 5;
  long l = x;
  assert(l == 5);
  _BitInt(33) y = -1;
  assert((unsigned _BitInt(33))y == 8589934591uwb);
  _Bool flag = (_BitInt(4))16;
  assert(!flag);
  assert((double)(_BitInt(40))1099511627775wb == -1.0);
  assert((_BitInt(12))1.9e3 == 1900);

  // no integer promotion: arithmetic in the bit-precise type
  unsigned _BitInt(4) u = 15;
  u += 1;
  assert(u == 0);
  u = 15;
  u++;
  assert(u == 0);
  _BitInt(4) s4 = 3;
  s4 += 1000; // computed in int, then converted
  assert(s4 == -5);
  _BitInt(7) d = -64;
  assert(d / 3 == -21 && d % 3 == -1);
  unsigned _BitInt(7) sh = 1;
  sh <<= 6;
  assert(sh == 64);
  sh >>= 3;
  assert(sh == 8);
  unsigned _BitInt(256) ubig = -1;
  assert(ubig + 1 == 0);
  _BitInt(256) big = 1;
  big <<= 200;
  assert(big > 0 && -big < 0);

  // the types of the results (CBMC's Visual Studio mode has no _Generic)
#ifdef __GNUC__
  assert(_Generic(x + x, _BitInt(33): 1, default: 0));
  assert(
    _Generic((unsigned _BitInt(64))1 + 1LL, unsigned long long: 1, default: 0));
  assert(_Generic((_BitInt(65))1 + 1ULL, _BitInt(65): 1, default: 0));
  assert(_Generic((_BitInt(8))1 + (char)1, int: 1, default: 0));
  assert(_Generic(-(unsigned _BitInt(8))1, unsigned _BitInt(8): 1, default: 0));
  assert(_Generic((_BitInt(8))1 << 1, _BitInt(8): 1, default: 0));
  assert(_Generic((_BitInt(64))1, long long: 0, _BitInt(64): 1));
#endif
  assert(sizeof(x + 1) == sizeof(_BitInt(33)));

  return 0;
}
