struct S
{
  int a;
  int b;
};

// A function that DFCC does not instrument (through its `nondet` prefix) and
// writes a member of what its parameter points to.
void nondet_fill(struct S *s)
{
  s->a = 5;
}

void foo(struct S *s)
  // clang-format off
  __CPROVER_requires(__CPROVER_is_fresh(s, sizeof(*s)))
  __CPROVER_assigns(s->a)
// clang-format on
{
  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      nondet_fill(s);
    }
}

int main()
{
  struct S s;
  foo(&s);
  return 0;
}
