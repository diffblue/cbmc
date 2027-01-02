// f leaves through one of two return statements.
int f(int x)
{
  if(x)
    return 1;
  return 2;
}

int main(void)
{
  // Each call of f enters f with a stack depth of 2 and leaves it with a
  // stack depth of 1 again.
  int r = f(0) + f(1) + f(0);
  __CPROVER_assert(r == 5, "f returns its values");
  return 0;
}
