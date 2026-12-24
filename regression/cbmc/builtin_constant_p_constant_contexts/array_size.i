// GCC's front end answers __builtin_constant_p of an argument that it cannot
// fold with 0 only without optimisation; with optimisation it leaves the
// answer to the optimiser, which answers 1 for the parameter of an inlined
// function.  An array size that depends on such an answer is then not an
// integer constant expression, and the array is a variable-length array: the
// functions below return 1 with gcc -O0 and clang, and 2 with gcc -O2 (gcc
// 15, clang 21).  Where a variable-length array is not allowed, GCC with
// optimisation rejects the program, which GCC without optimisation and Clang
// accept with the front end's answer.
static inline int array(int x)
{
  int a[__builtin_constant_p(x) + 1];
  return sizeof(a) / sizeof(int);
}

static inline int type_name(int x)
{
  return sizeof(int[__builtin_constant_p(x) + 1]) / sizeof(int);
}

static inline int type_definition(int x)
{
  typedef int T[__builtin_constant_p(x) + 1];
  T t;
  return sizeof(t) / sizeof(int);
}

static inline int pointer(int x)
{
  int(*q)[__builtin_constant_p(x) + 1] = 0;
  return sizeof(*q) / sizeof(int);
}

static inline int type_of(int x)
{
  __typeof__(int[__builtin_constant_p(x) + 1]) t;
  return sizeof(t) / sizeof(int);
}

static inline int two_dimensions(int x)
{
  int a[2][__builtin_constant_p(x) + 1];
  return sizeof(a) / sizeof(int);
}

// gcc -O2 rejects the following functions ("variable-sized object may not
// be initialized", "storage size of 'sa' isn't constant", "compound literal
// has variable size", "expression in static assertion is not constant")
static inline int initialized(int x)
{
  int a[__builtin_constant_p(x) + 1] = {0};
  return sizeof(a) / sizeof(int);
}

static inline int static_storage(int x)
{
  static int sa[__builtin_constant_p(x) + 1];
  return sizeof(sa) / sizeof(int);
}

static inline int compound_literal(int x)
{
  return sizeof((int[__builtin_constant_p(x) + 1]){0}) / sizeof(int);
}

static inline int static_assertion(int x)
{
  int b[__builtin_constant_p(x) + 1];
  _Static_assert(sizeof(b) == sizeof(int), "sizeof(b)");
  _Static_assert(
    sizeof(int[__builtin_constant_p(x) + 1]) == sizeof(int),
    "sizeof(int[__builtin_constant_p(x) + 1])");
  return sizeof(b) / sizeof(int);
}

// the type is not evaluated
static inline int alignment(int x)
{
  return _Alignof(int[__builtin_constant_p(x) + 1]);
}

int main(int argc, char **argv)
{
  int j = argc;

  // the front end folds 1 << 31 (with a warning), so that the array has a
  // constant size and may be initialized
  char buf1[__builtin_constant_p(1 << 31) ? 4 : 8] = {0};
  char buf2[__builtin_constant_p(1 << 31) ? 4 : 8];
  _Static_assert(sizeof(buf1) == 4, "sizeof(buf1)");
  _Static_assert(sizeof(buf2) == 4, "sizeof(buf2)");
  // gcc -O0 and clang accept this initialization, gcc -O2 does not
  int c[__builtin_constant_p(j) + 1] = {0};
  _Static_assert(sizeof(c) == sizeof(int), "sizeof(c)");

  int n = array(3);
  __CPROVER_assert(n == 1 || n == 2, "array");
  __CPROVER_assert(n == 1, "array may be 2");
  n = type_name(3);
  __CPROVER_assert(n == 1 || n == 2, "type name");
  __CPROVER_assert(n == 1, "type name may be 2");
  n = type_definition(3);
  __CPROVER_assert(n == 1 || n == 2, "type definition");
  __CPROVER_assert(n == 1, "type definition may be 2");
  n = pointer(3);
  __CPROVER_assert(n == 1 || n == 2, "pointer");
  __CPROVER_assert(n == 1, "pointer may be 2");
  n = type_of(3);
  __CPROVER_assert(n == 1 || n == 2, "typeof");
  __CPROVER_assert(n == 1, "typeof may be 2");
  n = two_dimensions(3);
  __CPROVER_assert(n == 2 || n == 4, "two dimensions");
  __CPROVER_assert(n == 2, "two dimensions may be 4");
  __CPROVER_assert(initialized(3) == 1, "initialized");
  __CPROVER_assert(static_storage(3) == 1, "static storage");
  __CPROVER_assert(compound_literal(3) == 1, "compound literal");
  n = static_assertion(3);
  __CPROVER_assert(n == 1 || n == 2, "static assertion");
  __CPROVER_assert(alignment(3) == _Alignof(int), "alignment");
  __CPROVER_assert(0, "WRONG (must FAIL)");
  return buf1[0] + c[0];
}
