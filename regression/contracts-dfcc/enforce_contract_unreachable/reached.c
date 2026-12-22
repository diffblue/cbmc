int foo(int x)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value == x + 1)
// clang-format on
{
  // violates the contract
  return x;
}

int helper(int x)
{
  return foo(x);
}

int main()
{
  int x;
  helper(x);
  return 0;
}
