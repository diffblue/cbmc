int main()
{
  unsigned t;
  unsigned N;
  __CPROVER_assume(N > 0 && N < 4);
  unsigned j = 0;
  while(1)
    // clang-format off
    __CPROVER_assigns(j)
    __CPROVER_loop_invariant(j <= N)
    // clang-format on
    {
      t = j;
      if(j == N)
        break;
      ++j;
    }
  for(unsigned k = 0; k < N; ++k)
    // clang-format off
    __CPROVER_loop_invariant(k <= N && t == N)
    // clang-format on
    {
    }
  return 0;
}
