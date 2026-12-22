int main()
{
  unsigned t;
  for(unsigned i = 0; i < 3; ++i)
    // clang-format off
    __CPROVER_assigns(i, t)
    __CPROVER_loop_invariant(i <= 3)
    // clang-format on
    {
      _Bool nondet;
      // The lifetime of t starts here (Kani's model of StorageLive).
      __CPROVER_dead_object =
        __CPROVER_dead_object == &t ? (void *)0 : __CPROVER_dead_object;
      t = i;
      // The lifetime of t ends here (Kani's model of StorageDead).
      __CPROVER_dead_object = nondet ? &t : __CPROVER_dead_object;
    }
  return 0;
}
