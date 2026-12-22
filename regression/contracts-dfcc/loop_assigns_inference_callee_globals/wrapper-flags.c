int g;

void foo(int n)
  // clang-format off
  __CPROVER_requires(0 <= n && n <= 3)
  __CPROVER_assigns(g)
// clang-format on
{
  g = n;
}

void driver(void)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      if(i == 2)
        foo(i);
    }
}

int main(void)
{
  driver();
  return 0;
}
