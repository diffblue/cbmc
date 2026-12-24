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
// initializers of objects of static storage duration are constant
// expressions
static int s = __builtin_constant_p(g);
int t = __builtin_constant_p(g);
int arr[] = {__builtin_constant_p(g)};
struct O
{
  char a[4];
};

// GCC folds __builtin_constant_p of a non-constant only after inlining, so
// the size of a local array depends on it: f(3) gives 1 without optimisation
// and 2 with -O2 (gcc 15), clang gives 1
static inline int f(int x)
{
  int a[__builtin_constant_p(x) + 1];
  return sizeof(a) / sizeof(int);
}

// an offsetof designator need not be constant: offset(3) is 1 without
// optimisation and 2 with -O2 (gcc 15 and clang 21)
static inline unsigned long offset(int x)
{
  return __builtin_offsetof(struct O, a[__builtin_constant_p(x) + 1]);
}

int main(int argc, char **argv)
{
  static int u = __builtin_constant_p(g);
  int l = argc;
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
  __CPROVER_assert(s == 0, "static initializer");
  __CPROVER_assert(t == 0, "file-scope initializer");
  __CPROVER_assert(u == 0, "block-scope static initializer");
  __CPROVER_assert(arr[0] == 0, "aggregate initializer");
  // an offsetof designator need not be constant, but is in a constant
  // expression
  _Static_assert(
    __builtin_offsetof(struct O, a[__builtin_constant_p(l) + 1]) == 1,
    "offsetof");
  int r = __builtin_constant_p(argc);
  __CPROVER_assert(r == 0 || r == 1, "outside constant expressions");
  // the body of a quantifier keeps the front end's answer
  __CPROVER_assert(
    __CPROVER_forall {
      int i;
      !(0 <= i && i < 1) || __builtin_constant_p(g) == 0
    },
    "quantifier");
  __CPROVER_assert(r == 0, "may be 1");
  unsigned long o = offset(3);
  __CPROVER_assert(o == 1 || o == 2, "offsetof at run time");
  __CPROVER_assert(o == 1, "offsetof at run time may be 2");
  int n = f(3);
  __CPROVER_assert(n == 1 || n == 2, "local array size");
  __CPROVER_assert(n == 1, "local array size may be 2");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return 0;
}
