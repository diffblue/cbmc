int x;
int y;

void a_mid(void);

void l_loop(void)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      if(x == 0)
        a_mid();
    }
}

void c_set(int *p, int *q)
{
  *p = 1;
}

void a_mid(void)
{
  c_set(&x, &y);
}

int main(void)
{
  int old = x;
  l_loop();
  __CPROVER_assert(x == old, "x unchanged");
  return 0;
}
