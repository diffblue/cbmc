// A function that DFCC does not instrument (through its `nondet` prefix) and
// writes a member of what its parameter points to.
struct S
{
  int a;
  int b;
};

void nondet_fill(struct S *s)
{
  s->a = 5;
}

int main()
{
  struct S arr[3] = {{0, 1}, {0, 1}, {0, 1}};
  struct S v[2] = {{0, 1}, {0, 1}};
  struct S w[2] = {{0, 1}, {0, 1}};
  struct S *q = w;

  for(int i = 0; i < 3; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 3)
    // clang-format on
    {
      nondet_fill(&arr[i]);
    }
  __CPROVER_assert(arr[2].a == 0, "arr[2].a written");

  // The writes happen in a later iteration than the first, so that the
  // assertions after the loop only fail if the loop havocs their targets.
  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
      {
        nondet_fill(&v[1]);
        nondet_fill(q + 1);
      }
    }
  __CPROVER_assert(v[1].a == 0, "v[1].a written");
  __CPROVER_assert(v[0].a == 0, "v[0].a not written");
  __CPROVER_assert(w[1].a == 0, "w[1].a written");
  return 0;
}
