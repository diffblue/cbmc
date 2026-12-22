int main()
{
  int x = 0;
  while(x == 0)
    // clang-format off
    __CPROVER_assigns()
    __CPROVER_loop_invariant(1 == 1)
    // clang-format on
    {
      x = 1;
    }
  return 0;
}
