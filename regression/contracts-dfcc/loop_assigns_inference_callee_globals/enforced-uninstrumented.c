int shadow;

void __VERIFIER_monitor(void)
{
  shadow = shadow + 1;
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
      __VERIFIER_monitor();
    }
}

int main(void)
{
  foo();
  return 0;
}
