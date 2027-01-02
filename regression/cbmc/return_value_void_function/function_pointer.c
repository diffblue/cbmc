int counter;

void bump(int n)
{
  counter += n;
}

int main(void)
{
#ifdef CONSTANT
  int (*const p)(int) = (int (*)(int))bump;
#else
  int (*p)(int) = (int (*)(int))bump;
#endif
  int r = 42;
  r = p(1);
  __CPROVER_assert(counter == 1, "bump was called");
  __CPROVER_assert(r == 42, "r may differ from 42");
  __CPROVER_assert(r != 42, "r may be 42");
  return 0;
}
