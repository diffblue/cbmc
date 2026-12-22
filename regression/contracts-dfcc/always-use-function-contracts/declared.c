/// \file
/// Call a function that is declared with a contract but has no body.

int callee(int x)
  // clang-format off
  __CPROVER_requires(0 < x && x < 100)
  __CPROVER_ensures(__CPROVER_return_value > x);
// clang-format on

int foo(int x)
  // clang-format off
  __CPROVER_requires(0 < x && x < 100)
  __CPROVER_ensures(__CPROVER_return_value > x)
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
