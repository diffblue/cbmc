int hits;

void __VERIFIER_monitor(void)
{
  hits++;
}

void l_loop(void)
{
  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      __VERIFIER_monitor();
    }
}

int main(void)
{
  hits = 0;
  l_loop();
  // false: the loop calls __VERIFIER_monitor three times
  __CPROVER_assert(hits != 3, "the loop does not call __VERIFIER_monitor");
  return 0;
}
