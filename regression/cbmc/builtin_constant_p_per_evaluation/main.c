// Where compilers may give either answer, each evaluation of
// __builtin_constant_p chooses one of its own, so an occurrence may give
// different answers in two iterations of a loop.  A compiler gives the same
// answer each time, but which one depends on the compiler and on the
// optimisation level, and a choice per occurrence would be wrong for an
// inline function that is inlined at some calls and not at others.
int g;

int main(void)
{
  int first = __builtin_constant_p(g);
  for(int i = 0; i < 2; ++i)
    __CPROVER_assert(__builtin_constant_p(g) == first, "may differ");
  return 0;
}
