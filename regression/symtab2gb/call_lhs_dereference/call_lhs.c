// The source of call_lhs.json_symtab (see test.desc), in which the
// assignment *ps[i] = f(); is a function call whose left-hand side is
// *ps[i].  ps[i] may point to a or b, so symbolic execution binds the
// pointer to a variable when it dereferences the left-hand side.
int f(void)
{
  return 1;
}

int main(void)
{
  int a = 0, b = 0;
  int *ps[2] = {&a, &b};
  unsigned i;
  __CPROVER_assume(i < 2);
  *ps[i] = f();
  __CPROVER_assert(*ps[i] == 1, "the result is stored where ps[i] points");
  __CPROVER_assert(a + b == 1, "and nowhere else");
}
