#define N 10

int g;

void set_g(void)
{
  g = 2;
}

int main()
{
  g = 0;

  for(int i = 0; i < N; i++)
    // clang-format off
    __CPROVER_assigns(i, g)
    __CPROVER_loop_invariant(0 <= i && i <= N)
    // clang-format on
    {
      for(int j = 0; j < N; j++)
        // clang-format off
        __CPROVER_loop_invariant(0 <= j && j <= N)
        // clang-format on
        {
          if(j == 5)
            set_g();
        }
    }
  __CPROVER_assert(g == 0, "g written in the inner loop"); // must fail
  return 0;
}
