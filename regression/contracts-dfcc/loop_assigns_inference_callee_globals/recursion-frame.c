void l_loop(int n, int *out)
{
  int acc = 0;
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      if(i == 1 && n > 0)
        l_loop(n - 1, &acc);
    }
  __CPROVER_assert(acc == 0, "acc unchanged");
  *out = 1;
}

int main(void)
{
  int r = 0;
  l_loop(1, &r);
  return 0;
}
