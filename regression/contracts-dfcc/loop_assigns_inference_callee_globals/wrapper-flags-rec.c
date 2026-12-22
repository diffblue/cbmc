int g;

void foo(int n)
  // clang-format off
  __CPROVER_requires(0 <= n && n <= 3)
  __CPROVER_assigns(g)
// clang-format on
{
  for(g = 0; g < 2; g++)
    // clang-format off
    __CPROVER_loop_invariant(1)
    // clang-format on
    {
      if(n > 0)
        foo(n - 1);
    }
}

int main(void)
{
  int n;
  foo(n);
  return 0;
}
