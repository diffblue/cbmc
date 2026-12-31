// The sign of the NaN result of a conversion from float to double, with a
// nondeterministic operand, so that the solver encoding computes it. The
// .desc files state which properties hold.

unsigned int nondet_unsigned_int(void);

int main(void)
{
  // a negative quiet NaN with any payload
  union
  {
    unsigned int i;
    float f;
  } un = {nondet_unsigned_int()};
  __CPROVER_assume((un.i & 0xFFC00000u) == 0xFFC00000u);

  double d = un.f;
  __CPROVER_assert(__CPROVER_isnand(d), "convert_n is a NaN");
  __CPROVER_assert(__CPROVER_signd(d), "convert_n is negative");
  __CPROVER_assert(!__CPROVER_signd(d), "convert_n is positive");

  return 0;
}
