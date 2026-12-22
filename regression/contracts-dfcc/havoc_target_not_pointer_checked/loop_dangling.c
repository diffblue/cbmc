int main()
{
  int *p;
  {
    int x;
    p = &x;
  }
  for(unsigned i = 0; i < 3; ++i)
    // clang-format off
    __CPROVER_assigns(i, *p)
    __CPROVER_loop_invariant(i <= 3)
    // clang-format on
    {
    }
  return 0;
}
