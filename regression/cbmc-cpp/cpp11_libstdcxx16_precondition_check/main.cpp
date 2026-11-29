// libstdc++ 16 checks the preconditions of its functions without
// optimization (_GLIBCXX_ASSERTIONS, the default since GCC 15): a violated
// one calls std::__glibcxx_assert_fail, defined in the compiled library,
// which reports the failure and aborts.
#include <vector>

#ifdef __CPROVER__
unsigned nondet_unsigned();
#else
unsigned nondet_unsigned()
{
  return 1;
}
#endif

#ifdef VIOLATE
#  define LIMIT 3
#else
#  define LIMIT 2
#endif

int main()
{
  std::vector<int> v(2);
  unsigned i = nondet_unsigned();
  if(i >= LIMIT)
    return 0;
  // [sequence.reqmts]/120: a[n] requires n < a.size()
  int x = v[i];
  __CPROVER_assert(i < 2, "only a valid index reaches here");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return x;
}
