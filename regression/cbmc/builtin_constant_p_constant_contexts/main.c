// Constant expressions need a single value: there __builtin_constant_p
// gives the front end's answer (0 for a variable), elsewhere either answer.
// (With optimisation, GCC does not accept the static assertion and the case
// label below: it leaves __builtin_constant_p of a variable to the
// optimiser.)
int g;
int a1[__builtin_constant_p(g) ? -1 : 1];
enum
{
  E = __builtin_constant_p(g) + 2
};
struct B
{
  unsigned f : __builtin_constant_p(g) + 3;
};
static int s = __builtin_constant_p(g);

int main(int argc, char **argv)
{
  _Static_assert(!__builtin_constant_p(argc), "static assertion");
  _Static_assert(sizeof(a1) == sizeof(int), "array size");
  _Static_assert(E == 2, "enumerator");
  switch(argc)
  {
  case __builtin_constant_p(argc) + 5:
    return 1;
  }
  int c = __builtin_choose_expr(__builtin_constant_p(argc), 1, 2);
  __CPROVER_assert(c == 2, "__builtin_choose_expr");
  __CPROVER_assert(s == 0 || s == 1, "static initializer");
  int r = __builtin_constant_p(argc);
  __CPROVER_assert(r == 0 || r == 1, "outside constant expressions");
#ifdef __CPROVER__
  __CPROVER_assert(r == 0, "may be 1");
#endif
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
