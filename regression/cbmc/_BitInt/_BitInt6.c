#include <string.h>

// The value of an object of bit-precise integer type is in its value bits;
// the others are padding, which takes unspecified values.
_BitInt(4) nondet_bitint4(void);

int main(void)
{
  _BitInt(4) n = nondet_bitint4();
  __CPROVER_assert(n >= -8 && n <= 7, "nondet in range");
  _BitInt(4) m;
  __CPROVER_assert(m >= -8 && m <= 7, "uninitialized in range");

  unsigned char buf[8];
  memset(buf, 0xff, sizeof buf);
  _BitInt(33) y;
  memcpy(&y, buf, sizeof y);
  __CPROVER_assert(y == -1, "padding ignored");
  unsigned _BitInt(33) uy;
  memcpy(&uy, buf, sizeof uy);
  __CPROVER_assert(uy == 8589934591uwb, "unsigned padding ignored");

  _BitInt(33) arr[3] = {1, 2, 3};
  __CPROVER_assert(sizeof(arr) == 24, "array size");
  __CPROVER_assert((char *)&arr[1] - (char *)&arr[0] == 8, "element offset");
  return 0;
}
