/// \file
/// Check a recursive function against its contract.

int sum(int n)
  // clang-format off
  __CPROVER_requires(0 <= n && n <= 10)
  __CPROVER_ensures(
    0 <= __CPROVER_return_value && __CPROVER_return_value <= 10 * n)
// clang-format on
{
  if(n == 0)
    return 0;
  return n + sum(n - 1);
}

int main(void)
{
  int n;
  sum(n);
  return 0;
}
