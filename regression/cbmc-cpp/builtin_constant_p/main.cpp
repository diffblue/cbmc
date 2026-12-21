// __builtin_constant_p in C++.  A const-qualified integral variable that a
// constant initializes is usable in constant expressions, and GCC folds it.
// Constant expressions get the front end's answer, also the initializer of
// such a variable and array sizes, which are constant in C++.
const int k = 3;
int g;
int a1[__builtin_constant_p(g) + 1];

constexpr int forty_two()
{
  return 42;
}

__attribute__((noinline)) int id(int x)
{
  return x;
}

// Initializers that are constant-evaluated give the front end's answer, but
// the C++ front end does not evaluate calls of constexpr functions, for which
// g++ and clang++ answer 1 at -O0 and -O2
int s0 = __builtin_constant_p(g);
int s1 = __builtin_constant_p(forty_two());
// a dynamic initialization: g++ -O0 answers 0, g++ -O2 and clang++ 1
int s2 = id(__builtin_constant_p(forty_two()));

int main()
{
  static_assert(__builtin_constant_p(k), "k");
  static_assert(__builtin_constant_p(k * 2), "k * 2");
  static_assert(!__builtin_constant_p(g), "g");
  __CPROVER_assert(__builtin_constant_p(k * 2) == 1, "k * 2 at run time");
  __CPROVER_assert(sizeof(a1) == sizeof(int), "file-scope array size");
  int a2[__builtin_constant_p(g) + 1];
  __CPROVER_assert(sizeof(a2) == sizeof(int), "local array size");
  const int n = __builtin_constant_p(g) + 1;
  int a3[n];
  __CPROVER_assert(sizeof(a3) == sizeof(int), "array of constant size");
  __CPROVER_assert(n == 1, "constant variable");
  // a constexpr variable is constant-initialized, whatever its type
  constexpr double d = __builtin_constant_p(g);
  __CPROVER_assert(d == 0, "constexpr double");
  constexpr int *p = __builtin_constant_p(g) ? &g : nullptr;
  __CPROVER_assert(p == nullptr, "constexpr pointer");
  __CPROVER_assert(s0 == 0, "constant initialization");
#ifdef __CPROVER__
  static int t = id(__builtin_constant_p(forty_two()));
  __CPROVER_assert(s1 != 0, "may be 0: s1");
  __CPROVER_assert(s1 != 1, "may be 1: s1");
  __CPROVER_assert(s2 != 0, "may be 0: s2");
  __CPROVER_assert(s2 != 1, "may be 1: s2");
  __CPROVER_assert(t != 0, "may be 0: t");
  __CPROVER_assert(t != 1, "may be 1: t");
  // either answer at run time: g++ answers 0 for g, clang++ and g++ -O2 may
  // answer 1 for the call of a constexpr function
  int r = __builtin_constant_p(g);
  __CPROVER_assert(r != 1, "may be 1: g");
  int c = __builtin_constant_p(forty_two());
  __CPROVER_assert(c != 0, "may be 0: forty_two()");
  __CPROVER_assert(c != 1, "may be 1: forty_two()");
#endif
  return 0;
}
