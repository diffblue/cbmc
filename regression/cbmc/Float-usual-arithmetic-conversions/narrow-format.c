#include <assert.h>

// 7 exponent bits and 40 fraction bits: double contains all its values
typedef __CPROVER_floatbv[48][40] f48;
// 11 exponent bits and 20 fraction bits: 32 bits like float, but the
// exponent range of double
typedef __CPROVER_floatbv[32][20] f32e11;

int main(void)
{
  // The sum of an f48 and an int is rounded once, to f48. Rounding the exact
  // sum 1 + 2^-41 + 2^-53 to double gives 1 + 2^-41 (a tie, to even),
  // which rounds to 1 in f48 (again a tie, to even). Rounded once, it is
  // 1 + 2^-40.
  f48 x = (f48)0x1p-41 + (f48)0x1p-53;
  f48 sum = x + 1;
  assert(sum == (f48)1 + (f48)0x1p-40);
  assert(sizeof(x + 1) == sizeof(f48));

  // f48 and double: the f48 operand is converted to double
  assert(sizeof(x + 1.0) == sizeof(double));
  assert(x + 1.0 == 1 + 0x1p-41);

  // f32e11 is not converted to float, which cannot represent 2^-1040
  f32e11 tiny = (f32e11)0x1p-1040;
  assert(tiny > 0);
  assert(tiny * 2 == (f32e11)0x1p-1039);
  assert(sizeof(tiny * 2) == sizeof(f32e11));

  // float and f32e11: neither contains the other's values (float has more
  // fraction bits), both are converted to the format with 11 exponent bits
  // and 23 fraction bits
  assert(tiny > 0.0f);
  assert(sizeof(tiny + 0.0f) == 5);

  return 0;
}
