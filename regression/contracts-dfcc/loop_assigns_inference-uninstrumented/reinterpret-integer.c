// Functions that DFCC does not instrument (through their `__VERIFIER` prefix),
// which write through a pointer made of the bytes of an integer.
void __VERIFIER_union_integer(int *q)
{
  union
  {
    int *p;
    unsigned long l;
  } u;
  u.l = (unsigned long)q;
  *u.p = 2;
}

void __VERIFIER_cast_pointer(int *q)
{
  int *p;
  *(unsigned long *)&p = (unsigned long)q;
  *p = 2;
}

int main()
{
  int y1 = 1, y2 = 1;

  // The writes happen in a later iteration than the first, so that the
  // assertions after the loops only fail if the loops havoc their targets.
  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
        __VERIFIER_union_integer(&y1);
    }
  __CPROVER_assert(y1 == 1, "y1 written through an integer in a union");

  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
        __VERIFIER_cast_pointer(&y2);
    }
  __CPROVER_assert(y2 == 1, "y2 written through an integer stored as pointer");
  return 0;
}
