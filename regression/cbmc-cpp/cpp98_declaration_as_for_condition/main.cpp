// The condition of a for statement may be a declaration.
int f(int i)
{
  return 3 - i;
}

int main()
{
  int sum = 0;
  int iterations = 0;
  for(int i = 0; int x = f(i); ++i)
  {
    sum += x;
    ++iterations;
  }
  __CPROVER_assert(iterations == 3, "loop runs while x != 0");
  __CPROVER_assert(sum == 6, "sum of 3 + 2 + 1");

  int n = 0;
  for(int j = 0; bool b = j < 2; ++j)
  {
    if(b)
      ++n;
  }
  __CPROVER_assert(n == 2, "bool condition declaration");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
