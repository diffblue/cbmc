int a, b, c, d, e, f;

void foo(void) __CPROVER_assigns(a, b, c, d, e, f)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_assigns(i, a, b, c, d, e, f)
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      a = i;
      f = i;
    }
}

int main()
{
  foo();
  return 0;
}
