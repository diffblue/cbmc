// __builtin_constant_p in a loop invariant: its answer is a constant, which
// has no side effects (macros such as byte swaps and min/max variants
// expand to __builtin_constant_p).  No compiler translates the invariant, so
// it is the front end's answer, the same in each copy of the invariant that
// the instrumentation makes.
int main(void)
{
  int i;
  for(i = 0; i < 3; ++i)
    // clang-format off
    __CPROVER_loop_invariant(__builtin_constant_p(i) == 0 && 0 <= i && i <= 3)
    // clang-format on
    {
    }
  __CPROVER_assert(i == 3, "i == 3");
  return 0;
}
