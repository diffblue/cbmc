// Rounding a floating-point result shifts its significand right by a
// distance that is about as wide as the exponent (sticky_right_shift).
// These formats have exponents of 34, 61 and 69 bits and small fractions,
// so the bits of that distance stand for shifts that are far wider than
// the significand, and some of them for shifts by 2^64 or more.

typedef __CPROVER_floatbv[40][5] e34_t;  // e = 34, f = 5
typedef __CPROVER_floatbv[82][20] e61_t; // e = 61, f = 20
typedef __CPROVER_floatbv[90][20] e69_t; // e = 69, f = 20

int main()
{
  // Squaring 0.5 n times gives 2^-(2^n). For n = e - 1 this is a
  // subnormal number, and its square rounds to zero.
  e34_t x34 = 0.5, zero34 = 0, a34;
  for(int i = 0; i < 33; i++)
    x34 = x34 * x34;
  __CPROVER_assume(a34 == x34);
  __CPROVER_assert(a34 > zero34, "e34: 2^-(2^33) is positive");
  __CPROVER_assert(a34 * a34 == zero34, "e34: its square is zero");

  e61_t x61 = 0.5, zero61 = 0, a61;
  for(int i = 0; i < 60; i++)
    x61 = x61 * x61;
  __CPROVER_assume(a61 == x61);
  __CPROVER_assert(a61 > zero61, "e61: 2^-(2^60) is positive");
  __CPROVER_assert(a61 * a61 == zero61, "e61: its square is zero");

  e69_t x69 = 0.5, zero69 = 0, a69;
  for(int i = 0; i < 68; i++)
    x69 = x69 * x69;
  __CPROVER_assume(a69 == x69);
  __CPROVER_assert(a69 > zero69, "e69: 2^-(2^68) is positive");
  __CPROVER_assert(a69 * a69 == zero69, "e69: its square is zero");

  // Converting to float rounds with the 69-bit exponent of the source.
  float f = a69;
  __CPROVER_assert(f == 0.0f, "e69: converted to float is zero");

  return 0;
}
