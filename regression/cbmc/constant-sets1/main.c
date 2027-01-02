int nondet_int(void);

int main(void)
{
  // n is 1 or 2 after the merge of the branches
  int n;
  if(nondet_int())
    n = 1;
  else
    n = 2;
  // so is a copy of n, and m is 10 or 20
  int k = n;
  int m = nondet_int() ? 10 : 20;

  // never entered: every value of n decides the condition
  while(n > 5)
    ++n;

  __CPROVER_assert(n != 3, "n is not 3");
  __CPROVER_assert((unsigned)k + 10u < 13u, "k + 10 is less than 13");
  __CPROVER_assert((unsigned char)m != 0, "m is not 0 as unsigned char");
  __CPROVER_assert(m >= 10, "m is at least 10");
  __CPROVER_assert(n == 1 || n == 2, "n is 1 or 2");
  return 0;
}
