// __builtin_constant_p in a contract: no compiler translates the contract,
// so it is the front end's answer (0 for a parameter), the same in each copy
// of a clause that the instrumentation makes.
int f(int n)
  // clang-format off
  __CPROVER_requires(__builtin_constant_p(n) == 0)
  __CPROVER_ensures(
    __CPROVER_return_value == n && __builtin_constant_p(n) == 0)
// clang-format on
{
  return n;
}

int main(void)
{
  int x;
  int y = f(x);
  __CPROVER_assert(y == x, "y == x");
  return 0;
}
