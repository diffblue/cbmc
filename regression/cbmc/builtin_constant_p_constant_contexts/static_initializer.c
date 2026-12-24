// The initializer of an object of static storage duration is a constant
// expression, in which __builtin_constant_p gives the front end's answer.
// CBMC's model of the front end does not fold calls of built-in functions
// and statement expressions, which gcc and clang fold (both answer 1 for s1
// and t2 at -O0 and -O2), and uses the values of const-qualified objects as
// one compiler version and optimisation level does (gcc -O1 and clang answer
// 1 for t1, gcc -O0 0).  These initializers keep either answer.

int g;
static int s0 = __builtin_constant_p(g);
static int s1 = __builtin_constant_p(__builtin_abs(-3));

int main(void)
{
  static const int lscj = 6;
  static int t1 = __builtin_constant_p(lscj);
  static int t2 = __builtin_constant_p(({ 3; }));
  __CPROVER_assert(s0 == 0, "s0");
  __CPROVER_assert(s1 == 0, "s1 may be 1");
  __CPROVER_assert(t1 == 0, "t1 may be 1");
  __CPROVER_assert(t2 == 0, "t2 may be 1");
  return 0;
}
