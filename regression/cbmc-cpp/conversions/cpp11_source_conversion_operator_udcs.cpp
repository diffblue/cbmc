// N5008 [over.match.copy]/1: when copy-initializing (or otherwise converting
// to) a class type T from an expression of class type S, the candidate
// functions are BOTH the converting constructors of T AND the (non-explicit)
// conversion functions of S that yield T (or a type convertible to T).  Here T
// has no constructor taking S, but S has `operator T()`, so:
//   * is_constructible<T, S> is TRUE   ([meta.unary.prop])
//   * is_convertible<S, T>   is TRUE   ([meta.rel]/[conv])
// clang++ agrees (__is_convertible_to is a clang and MSVC built-in, which
// cbmc's front end provides; g++ only has __is_convertible).
//
// The traits' operand behaves like declval<S>(), a class prvalue; per
// [class.mfct.non-static]/1-2 + [over.match.funcs.general]/5 +
// [class.temporary]/2.3 it may be the implicit object argument of S's
// conversion function (a `const S&` `this`) via temporary materialization.
//
// Non-vacuous: assertion 3 ("WRONG") must FAIL.

extern "C" void __CPROVER_assert(int, const char *);

struct T
{
  int x;
  T(int v) : x(v)
  {
  }
};

struct S
{
  operator T() const
  {
    return T(42);
  }
};

int main()
{
  __CPROVER_assert(
    __is_constructible(T, S), "T is_constructible from S via operator T()");
  __CPROVER_assert(
    __is_convertible_to(S, T), "S is_convertible to T via operator T()");
  __CPROVER_assert(!__is_constructible(T, S), "WRONG must FAIL");
  return 0;
}
