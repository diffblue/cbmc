// [temp.fct.general]/2 + [over.match]: a member function template and a
// non-template member function may have the same signature (e.g. `unsigned f()`
// and `template<class U> unsigned f()`).  A call `f<U>()` with explicit
// template arguments selects the template ([temp.arg.explicit]); a call `f()`
// selects the non-template.  Each template specialization is a distinct entity
// ([temp.type]/1), so f<char>() and f<int>() must be independent of each other
// and of the non-template f().
//
// The three entities must not collide on one symbol: f<char>() and f<int>()
// would then share the non-template's body and return 0 (unsound).

struct TC
{
  unsigned f()
  {
    return 0;
  } // non-template overload

  template <class U>
  unsigned f() // value-dependent member function template
  {
    return sizeof(U);
  }
};

int main()
{
  TC t;
  unsigned a = t.f<char>();
  unsigned b = t.f<int>();
  unsigned n = t.f();
  __CPROVER_assert(a == 1, "f<char>() == 1");
  __CPROVER_assert(b == sizeof(int), "f<int>() distinct entity");
  __CPROVER_assert(n == 0, "non-template f() == 0");
  // non-vacuity: holds only under the (unsound) collision, so it must FAIL.
  __CPROVER_assert(
    b == 0, "WRONG: f<int>()==0 only under collision (must FAIL)");
  return 0;
}
