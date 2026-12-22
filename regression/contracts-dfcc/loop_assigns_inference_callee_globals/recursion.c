int x;

void l_loop(int n);

void back(int n)
{
  x = n;
  l_loop(n);
}

void l_loop(int n)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      if(i == 1 && n > 0)
        back(n - 1);
    }
}

int main(void)
{
  x = 5;
  l_loop(1);
  __CPROVER_assert(x == 5, "x unchanged");
  return 0;
}
