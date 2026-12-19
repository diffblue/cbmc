int nondet_int(void);

int main(void)
{
  int c = nondet_int();
  int n;
  if(c)
    n = 1;
  else
    n = 2;

  // the constants of n give different results: left to the solver
  if(c)
    __CPROVER_assert(n == 1, "n is 1 if c");
  __CPROVER_assert(n == 1, "n is 1");
  __CPROVER_assert(n < 2, "n is less than 2");
  __CPROVER_assert(n + c != 3, "n + c is not 3");
  return 0;
}
