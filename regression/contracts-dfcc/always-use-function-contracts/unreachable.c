/// \file
/// Reach the checked function only through a function with a contract.

int foo(void)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value == 7)
// clang-format on
{
  return 8;
}

int api(void)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value >= 0)
// clang-format on
{
  int result = foo();
  return result < 0 ? 0 : result;
}

int main(void)
{
  api();
  return 0;
}
