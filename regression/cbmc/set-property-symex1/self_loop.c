// Symbolic execution replaces the loop `while(x);` by an assumption (unless
// --no-self-loops-to-assumptions is given), so it adds no unwinding assertion
// for it.
int main(void)
{
  int x;
  while(x)
    ;
  __CPROVER_assert(x == 0, "x is 0");
  return 0;
}
