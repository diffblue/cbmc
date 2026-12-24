// Header-free regression test.
//
// N5008 [temp.deduct.call]/3: for a forwarding reference `T&&` and an lvalue
// argument of type A, T is deduced as "lvalue reference to A" (preserving cv-
// qualifiers).  This must work for an enumeration argument just as for any
// other type, so a const enum argument yields a `const E&` parameter, which
// the const enum lvalue binds.
//
// Reduced from src/util/validate_expressions.cpp, whose
// `call_on_expr<...>(ns, vm)` forwards a `const validation_modet` (a
// `enum class`) through a forwarding-reference parameter pack.

extern "C" void __CPROVER_assert(int, const char *);

enum class mode
{
  a,
  b
};

template <typename T>
int pass(T &&)
{
  return 7;
}

int main()
{
  const mode m = mode::a;
  __CPROVER_assert(pass(m) == 7, "forwarding-ref accepts a const enum lvalue");
  __CPROVER_assert(pass(m) == 9, "WRONG: must fail");
  return 0;
}
