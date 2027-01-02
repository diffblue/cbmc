int main()
{
  unsigned u = 0xffffffffu;
  unsigned r1 = u + 1;
  __CPROVER_assert(r1 == 0, "unsigned + wraps around");
  __CPROVER_assert(u + 1 == 0, "unsigned + wraps around in a condition");

  unsigned r2 = u;
  r2++;
  __CPROVER_assert(r2 == 0, "unsigned ++ wraps around");

  unsigned zero = 0;
  unsigned r3 = zero - 1;
  __CPROVER_assert(r3 == 0xffffffffu, "unsigned - wraps around");

  unsigned half = 0x10000u;
  unsigned r4 = half * half;
  __CPROVER_assert(r4 == 0, "unsigned * wraps around");

  unsigned long long w = 0xffffffffffffffffull;
  unsigned long long r5 = w * 2;
  __CPROVER_assert(r5 == 0xfffffffffffffffeull, "64-bit unsigned * wraps");

  unsigned one = 1;
  unsigned r6 = -one;
  __CPROVER_assert(r6 == 0xffffffffu, "unsigned unary - wraps around");

  signed char c = -128;
  signed char r7 = c - 1;
  __CPROVER_assert(r7 == 127, "conversion of the int result to signed char");

  return 0;
}
