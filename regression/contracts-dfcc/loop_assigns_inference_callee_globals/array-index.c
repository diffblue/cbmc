int a[4];

void set(int k)
{
  a[k] = 7;
}

void l_loop(void)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      set(i);
    }
}

int main(void)
{
  l_loop();
  // fails only if the loop havocs a: its body sets a[0] to 7
  __CPROVER_assert(a[0] == 0 || a[0] == 7, "a[0] is 0 or 7");
  return 0;
}
