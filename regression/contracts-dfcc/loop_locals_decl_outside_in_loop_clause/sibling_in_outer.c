int main()
{
  unsigned t;
  unsigned N;
  __CPROVER_assume(N < 4);
  for(unsigned i = 0; i < 3; ++i)
    // clang-format off
    __CPROVER_assigns(i)
    __CPROVER_loop_invariant(i <= 3)
    // clang-format on
    {
      t = 0;
      for(unsigned j = 0; j < N; ++j)
        // clang-format off
        __CPROVER_loop_invariant(j <= N && t <= j)
        // clang-format on
        {
          t = j;
        }
      for(unsigned k = 0; k < N; ++k)
        // clang-format off
        __CPROVER_loop_invariant(k <= N && t <= N)
        // clang-format on
        {
        }
    }
  return 0;
}
