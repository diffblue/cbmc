/// \file
/// Call a file-local function that has a contract.

static int callee(void)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value >= 0)
// clang-format on
{
  return 7;
}

int foo(void)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value == 7)
// clang-format on
{
  return callee();
}

int main(void)
{
  foo();
  return 0;
}
