struct T
{
  int a;
  int b;
};

// A function that DFCC does not instrument (through its `__VERIFIER` prefix)
// and writes what its parameter points to.
void __VERIFIER_write(int *p)
{
  *p = 2;
}

void loop(struct T *t)
{
  struct T s = {1, 1};

  // The writes happen in a later iteration than the first, so that the
  // assertions after the loop only fail if the loop havocs their targets.
  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
      {
        __VERIFIER_write(&s.a);
        __VERIFIER_write(&t->b);
      }
    }
  __CPROVER_assert(s.a == 1, "s.a written through the address of a member");
}

int main()
{
  struct T t = {1, 1};
  loop(&t);
  __CPROVER_assert(t.b == 1, "t.b written through the address of a member");
  return 0;
}
