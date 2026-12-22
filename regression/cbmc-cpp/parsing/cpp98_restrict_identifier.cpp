extern "C" void __CPROVER_assert(bool, const char *);

// `restrict` is a C11 keyword (C11 6.4.1) but NOT reserved in C++
// ([lex.key]); it is a valid identifier.  CBMC's own miniBDD declares
// `mini_bddt restrict(const mini_bddt &, ...)`.  C and C++ share CBMC's
// ansi-c scanner, so `restrict' must be a keyword in C mode only (as _Bool
// is).  __restrict/__restrict__ are keywords in both languages (GNU
// extension).
// g++/clang++ accept and verify at runtime.
int restrict(int x)
{
  return x + 1;
}

int main()
{
  __CPROVER_assert(restrict(41) == 42, "restrict is an identifier in C++");
  return 0;
}
