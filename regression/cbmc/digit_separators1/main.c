#include <assert.h>

int main(void)
{
  // C23 6.4.4.1 and 6.4.4.2: digit separators
  int dec = 1'000'000;
  unsigned hex = 0xDEAD'BEEF;
  int bin = 0b1'0;
  int oct = 0'17;
  double fraction = 0.500'000'000;
  double exponent = 1'0e1'0;
  double hexfloat = 0x1'0p1'0;
  char c = '1';

  assert(dec == 1000000);
  assert(hex == 0xDEADBEEFu);
  assert(bin == 2);
  assert(oct == 15);
  assert(fraction == 0.5);
  assert(exponent == 1e11);
  assert(hexfloat == 16384.0);
  assert(c == 49);
  assert(dec == 0);
  return 0;
}
