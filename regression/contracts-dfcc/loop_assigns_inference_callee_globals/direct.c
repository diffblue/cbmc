int x;

void set_x(void)
{
  int t = 1;
  x = t;
}

void l_loop(void)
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
  int old = x;
  l_loop();
  // fails only if the loop havocs x: its body sets x to 1
  __CPROVER_assert(x == 1 || x == old, "x is 1 or unchanged");
  return 0;
}
