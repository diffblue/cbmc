int nondet_int();
unsigned nondet_unsigned();

int main()
{
  int x = nondet_int();
  unsigned u = nondet_unsigned();

  // negation overflows for the smallest signed value
  __CPROVER_assert(
    __CPROVER_overflow_unary_minus(x) == (x == -2147483647 - 1), "signed");
  // and for every non-zero unsigned value
  __CPROVER_assert(__CPROVER_overflow_unary_minus(u) == (u != 0), "unsigned");

  return 0;
}
