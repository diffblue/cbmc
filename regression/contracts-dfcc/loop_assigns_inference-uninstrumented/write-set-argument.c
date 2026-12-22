// DFCC instruments `value`, which then takes the write set as its first
// parameter, before it instruments `loop`: it instruments functions in the
// order of the numbers of their identifiers in the string table, and `value`
// is one of the identifiers that CBMC predefines. `__VERIFIER_value` is not
// instrumented (through its `__VERIFIER` prefix), and its call of `value` has
// no argument for the write set parameter.
void value(int *a, int *b)
{
  *a = 2;
}

void __VERIFIER_value(int *p, int *q)
{
  value(p, q);
}

void loop(int *x, int *y)
{
  // The write happens in a later iteration than the first, so that the
  // assertion after the loop only fails if the loop havocs *x.
  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
        __VERIFIER_value(x, y);
    }
}

int main()
{
  int x = 1;
  int y = 1;
  loop(&x, &y);
  __CPROVER_assert(x == 1, "x written through the first parameter");
  return 0;
}
