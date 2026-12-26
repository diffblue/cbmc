int main()
{
  // an output of an approximated statement
  int out = 0;
  asm volatile("movl $1, %0" : "=r"(out));
  __CPROVER_assert(out == 0, "output of an approximated statement"); // fails

  // an output tied to an input by a matching constraint
  int x = 0, y = 5;
  asm("" : "=r"(x) : "0"(y));
  __CPROVER_assert(x == 5, "tied output"); // holds

  return 0;
}
