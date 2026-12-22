/// \file
/// Follow a recursive callee without a contract to a callee with one.

int callee(void)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value >= 0)
// clang-format on
{
  return 7;
}

int helper(int n)
{
  if(n > 0)
    return helper(n - 1);
  return callee();
}

int foo(void)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value == 7)
// clang-format on
{
  return helper(1);
}

int main(void)
{
  foo();
  return 0;
}
