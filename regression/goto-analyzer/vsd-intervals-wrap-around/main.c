int nondet_int();
unsigned nondet_unsigned();

int main()
{
  unsigned u = nondet_unsigned();
  unsigned v = nondet_unsigned();
  __CPROVER_assume(u >= 10 && u <= 20);
  __CPROVER_assume(v <= 10);

  // the assumptions bound the values exactly
  __CPROVER_assert(u <= 20, "u <= 20");
  __CPROVER_assert(v < 11, "v < 11");

  // the subtraction cannot wrap around
  __CPROVER_assert(u - v <= 20, "u - v <= 20");

  // but this one can
  unsigned w = nondet_unsigned();
  __CPROVER_assume(w >= 10);
  __CPROVER_assert(30 - w <= 20, "30 - w <= 20");

  // all of these additions wrap around
  int x = nondet_int();
  __CPROVER_assume(x >= 2147483646);
  __CPROVER_assert(x + 2 > 0, "x + 2 > 0");

  return 0;
}
