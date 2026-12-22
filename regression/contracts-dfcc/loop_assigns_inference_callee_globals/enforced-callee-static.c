int count(void)
{
  static int n;
  return ++n;
}

void foo(void)
  // clang-format off
  __CPROVER_requires(1)
  __CPROVER_assigns()
// clang-format on
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      count();
    }
}

int main(void)
{
  foo();
  return 0;
}
