#include <math.h>

// The bit patterns of the quiet NaNs that nan, nanf, __builtin_nan and NAN
// (GCC's __builtin_nanf) return, and of that of nanl converted to double.
// The .desc files set EXPECTED_DOUBLE and EXPECTED_FLOAT; compiled with
// -DNATIVE, this program prints the results.

#ifdef NATIVE
#  include <stdio.h>
#  define CHECK(name, bits, expected) printf("%s %llx\n", name, bits)
#else
#  define CHECK(name, bits, expected)                                          \
    __CPROVER_assert((bits) == (expected), name)
#endif

int main()
{
  union
  {
    double d;
    unsigned long long i;
  } d;
  union
  {
    float f;
    unsigned int i;
  } f, m;
  d.d = nan("");
  CHECK("nan", (unsigned long long)d.i, EXPECTED_DOUBLE);
  f.f = nanf("");
  CHECK("nanf", (unsigned long long)f.i, EXPECTED_FLOAT);
  m.f = NAN;
  CHECK("NAN", (unsigned long long)m.i, EXPECTED_FLOAT);
  d.d = __builtin_nan("");
  CHECK("__builtin_nan", (unsigned long long)d.i, EXPECTED_DOUBLE);
  d.d = (double)nanl("");
  CHECK("nanl", (unsigned long long)d.i, EXPECTED_DOUBLE);
  return 0;
}
