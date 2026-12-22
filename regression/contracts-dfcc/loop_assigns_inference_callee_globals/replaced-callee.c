int x;

void set_x(void)
  // clang-format off
  __CPROVER_assigns(x)
  __CPROVER_ensures(x == 1)
  // clang-format on
  ;

void foo(void)
  // clang-format off
  __CPROVER_assigns(x)
// clang-format on
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      set_x();
    }
}

int main(void)
{
  foo();
  return 0;
}
