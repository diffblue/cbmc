// Each assertion must hold under the assumptions before it, and only those:
// an assumption after an assertion does not make it hold. The loop makes more
// assumptions than are conjoined flat, so the assertions after it are
// converted against handles for the assumptions before them.
unsigned nondet_unsigned(void);

int main(void)
{
  unsigned x = nondet_unsigned();
  __CPROVER_assert(x != 1, "before the first assumption");
  __CPROVER_assume(x != 1);
  __CPROVER_assert(x != 1, "after the first assumption");

  for(unsigned i = 0; i < 100; ++i)
    __CPROVER_assume(x != 100 + i);
  __CPROVER_assert(x != 1 && x != 100 && x != 199, "after the loop");

  unsigned y = nondet_unsigned();
  __CPROVER_assert(y != 2, "before the second assumption");
  __CPROVER_assume(y != 2);
  __CPROVER_assume(x != 3);
  __CPROVER_assert(x != 1 && y != 2 && x != 3, "after all assumptions");
  __CPROVER_assert(y != 4, "not implied by any assumption");

  return 0;
}
