int x;
int y;

void set_x(int *p, int *q)
{
  *p = 1;
}

void second(char *s)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      if(x == 0)
        first(s);
    }
}

void first(char *s)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      set_x(&x, &y);
    }
}

int main(void)
{
  char s[2] = {'1', 0};
  int old = x;
  second(s);
  __CPROVER_assert(x == old, "x unchanged");
  return 0;
}
