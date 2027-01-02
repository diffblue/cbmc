#include <assert.h>

// 34 exponent bits and 5 fraction bits: neither double nor any other
// standard floating type contains all of its values.
typedef __CPROVER_floatbv[40][5] f40;

int main(void)
{
  f40 tiny = (f40)0.5, huge = (f40)2;
  for(int i = 0; i < 11; ++i)
  {
    tiny = tiny * tiny;
    huge = huge * huge;
  }
  // tiny is 2^-2048 and huge is 2^2048, which double cannot represent

  // an integer operand is converted to the floating-point type
  assert(tiny > 0);
  assert(0 < tiny);
  assert(tiny != 0);
  assert(!(tiny == 0));
  assert(tiny + 0 > 0);
  assert(tiny * 1 == tiny);
  assert(huge - 1 == huge);
  assert(huge / 2 > 1);
  assert(sizeof(tiny + 1) == sizeof(f40));

  // so is the other operand of a conditional expression
  int c = 1;
  assert((c ? tiny : 0) > 0);

  // compound assignments compute in the type of the left-hand side
  f40 t = tiny;
  t += 0;
  assert(t > 0);
  t *= 2;
  assert(t / 2 == tiny);

  // floating-point operands are not promoted
  assert(-tiny < 0);
  assert(sizeof(-tiny) == sizeof(f40));

  // neither f40 nor double contains the other's values: both are compared
  // in a format with the exponent of f40 and the fraction of double
  assert(tiny > 0.0);
  assert(tiny < 0x1p-1074);
  assert(huge > 0x1p1023);
  assert(huge * 0 == 0);
  assert(sizeof(tiny + 0.0) == 11);

  return 0;
}
