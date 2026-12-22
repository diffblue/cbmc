// Functions that DFCC does not instrument (through their `__VERIFIER` prefix),
// which write through their parameter after accessing one of their locals as
// a type other than the one it was declared with. In each, the pointer that
// is written through is the parameter, so the summary is that the function
// writes through its parameter, or that its writes are unknown.
struct B
{
  int *p;
};

struct D
{
  struct B b;
  int x;
};

void __VERIFIER_union_pointer(int *q)
{
  union
  {
    int *p;
    unsigned long l;
  } u;
  u.p = q;
  *u.p = 2;
}

void __VERIFIER_void_pointer(int *q)
{
  int *p = q;
  void *v = &p;
  int **pp = v;
  **pp = 2;
}

void __VERIFIER_first_member(int *q)
{
  struct D d;
  d.b.p = q;
  struct B *b = (struct B *)&d;
  *b->p = 2;
}

void __VERIFIER_bytes(int *q)
{
  struct B s;
  char *c = (char *)&s;
  for(int i = 0; i < sizeof(s); ++i)
    c[i] = 0;
  s.p = q;
  *s.p = 2;
}

int main()
{
  int y1 = 1, y2 = 1, y3 = 1, y4 = 1;

  // The writes happen in a later iteration than the first, so that the
  // assertions after the loops only fail if the loops havoc their targets.
  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
        __VERIFIER_union_pointer(&y1);
    }
  __CPROVER_assert(y1 == 1, "y1 written through a pointer in a union");

  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
        __VERIFIER_void_pointer(&y2);
    }
  __CPROVER_assert(y2 == 1, "y2 written through a pointer to void");

  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
        __VERIFIER_first_member(&y3);
    }
  __CPROVER_assert(y3 == 1, "y3 written through a first member");

  for(int i = 0; i < 10; i++)
    // clang-format off
    __CPROVER_loop_invariant(0 <= i && i <= 10)
    // clang-format on
    {
      if(i == 5)
        __VERIFIER_bytes(&y4);
    }
  __CPROVER_assert(y4 == 1, "y4 written after writing bytes");
  return 0;
}
