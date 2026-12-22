int x;

void set_ptr(int *p)
{
  *p = 1;
}

void mid(void)
{
  set_ptr(&x);
}

void l_loop(void)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      mid();
    }
}

int main(void)
{
  int old = x;
  l_loop();
  // fails only if the loop havocs x: its body sets x to 1
  __CPROVER_assert(x == 1 || x == old, "x is 1 or unchanged");
  return 0;
}
