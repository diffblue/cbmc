// N5008 [meta.rel]/2: is_same<T, U>::value is true iff T and U name the same
// type, INCLUDING cv-qualifiers.  So:
//   is_same<const int, int>          is FALSE
//   is_same<int, const int>          is FALSE
//   is_same<const int*, int*>        is FALSE   (nested cv differs)
//   is_same<int, int>                is TRUE
//   is_same<const int, const int>    is TRUE
// g++ and clang++ agree.
//
// irept::operator== ignores the cv-qualifier comments (#constant /
// #volatile), so a comparison with it would report `const int` and `int` (and
// any cv-differing pair) as the same type.  std::pair's converting-constructor
// constraint machinery depends on the distinction to pick the right _PCC<>
// specialization (via
// _PCCFP = conditional<!is_same<_T1,_U1> || ..., _PCC<true,...>, _PCC<false,...>>)
// for pair<const int,int>.
//
// Non-vacuous: assertion "WRONG" must FAIL.

extern "C" void __CPROVER_assert(int, const char *);

int main()
{
  // Real properties (must hold):
  __CPROVER_assert(!__is_same(const int, int), "const int != int");
  __CPROVER_assert(!__is_same(int, const int), "int != const int");
  __CPROVER_assert(!__is_same(volatile int, int), "volatile int != int");
  __CPROVER_assert(
    !__is_same(const int *, int *), "const int* != int* (nested cv)");
  __CPROVER_assert(__is_same(int, int), "int == int");
  __CPROVER_assert(__is_same(const int, const int), "const int == const int");

  // Non-vacuity witness (must FAIL):
  __CPROVER_assert(__is_same(const int, int), "WRONG must FAIL");
  return 0;
}
