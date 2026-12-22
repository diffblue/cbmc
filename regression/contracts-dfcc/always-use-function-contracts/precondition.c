/// \file
/// Call a callee without establishing its precondition.

int callee(int x)
  // clang-format off
  __CPROVER_requires(x > 0)
  __CPROVER_ensures(__CPROVER_return_value == x)
// clang-format on
{
  return x;
}

int foo(int x)
  // clang-format off
  __CPROVER_ensures(__CPROVER_return_value == x)
// clang-format on
{
  return callee(x);
}

int main(void)
{
  int x;
  foo(x);
  return 0;
}
