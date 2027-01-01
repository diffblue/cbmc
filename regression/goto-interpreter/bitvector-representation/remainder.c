int main()
{
  int a = -7;
  int r1 = a % 2;
  __CPROVER_assert(r1 == -1, "the remainder has the sign of the dividend");

  int b = -2;
  int r2 = 7 % b;
  __CPROVER_assert(r2 == 1, "a negative divisor");

  unsigned u = 7;
  unsigned r3 = u % 4u;
  __CPROVER_assert(r3 == 3, "unsigned remainder");

  unsigned r4 = a % 4u;
  __CPROVER_assert(r4 == 1, "the dividend is converted to unsigned");

  signed char c = -100;
  signed char r5 = c % 7;
  __CPROVER_assert(r5 == -2, "remainder of a promoted signed char");

  return 0;
}
