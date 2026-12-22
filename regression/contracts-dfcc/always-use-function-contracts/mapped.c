/// \file
/// Map a callee without its own contract to a separate contract.

int callee(void)
{
  return 8;
}

int spec(void)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value == 7);
// clang-format on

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
