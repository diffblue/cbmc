int main()
{
  unsigned a = 5;
  unsigned r1 = a & 3u;
  __CPROVER_assert(r1 == 1, "& on unsigned operands");

  int m = -1;
  int r2 = m & 5;
  __CPROVER_assert(r2 == 5, "& on a negative operand");

  int five = 5;
  unsigned r3 = five & 3u;
  __CPROVER_assert(r3 == 1, "& on operands of different signedness");

  int e = -8;
  int r4 = e | 1;
  __CPROVER_assert(r4 == -7, "| on a negative operand");

  int r5 = m ^ 1;
  __CPROVER_assert(r5 == -2, "^ on a negative operand");

  int z = 0;
  int r6 = ~z;
  __CPROVER_assert(r6 == -1, "~ on a signed operand");

  int r7 = ~m;
  __CPROVER_assert(r7 == 0, "~ on a negative operand");

  unsigned char uc = 0;
  int r8 = ~uc;
  __CPROVER_assert(r8 == -1, "~ on a promoted unsigned char");

  unsigned uz = 0;
  unsigned r9 = ~uz;
  __CPROVER_assert(r9 == 0xffffffffu, "~ on an unsigned operand");

  return 0;
}
