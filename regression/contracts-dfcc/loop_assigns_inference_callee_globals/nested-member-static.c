int count(void)
{
  static struct S
  {
    struct
    {
      int f;
    } in;
  } s;
  return ++s.in.f;
}

void l_loop(void)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      count();
    }
}

int main(void)
{
  int before = count();
  l_loop();
  int after = count();
  // false: the loop calls count three times
  __CPROVER_assert(after != before + 4, "the loop does not call count");
  return 0;
}
