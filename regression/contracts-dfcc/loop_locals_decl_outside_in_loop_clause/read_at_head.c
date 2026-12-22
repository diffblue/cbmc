int main()
{
  unsigned t;
  unsigned N;
  __CPROVER_assume(N < 4);
  for(unsigned i = 0; i < 3; ++i)
    // clang-format off
    __CPROVER_loop_invariant(i <= 3)
    // clang-format on
    {
      if(i == 0)
        t = 0;
      for(unsigned j = 0; j < N; ++j)
        // clang-format off
        __CPROVER_loop_invariant(j <= N && t == 0)
        // clang-format on
        {
        }
      t = i;
    }
  return 0;
}
