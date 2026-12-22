int main()
{
  unsigned t;
  unsigned i = 0;
  while(i < 10)
    // clang-format off
    __CPROVER_assigns(i)
    __CPROVER_loop_invariant(i <= 10 && (i == 0 || t == i - 1))
    // clang-format on
    {
      t = i;
      i++;
    }
  return 0;
}
