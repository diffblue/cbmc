int main()
{
  int *p;

  // A quantified pointer: the Skolem constant for the exists is a pointer.
  // clang-format off
  _Bool b = __CPROVER_exists { int *q; q == p && q != 0 };
  // clang-format on
  __CPROVER_assume(b);

  __CPROVER_assert(p != 0, "p is not null");
  return 0;
}
