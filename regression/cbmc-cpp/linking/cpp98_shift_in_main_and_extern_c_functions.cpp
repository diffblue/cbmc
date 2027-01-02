// C++14 [expr.shift]/2 (CWG 1457): for a non-negative E1, E1 << E2 is
// defined if E1 * 2^E2 is representable in the corresponding unsigned
// type, so 1 << 31 is (in C11 it is undefined, 6.5.7/4).  main and the
// functions with C language linkage are C++ functions ([dcl.link]/1),
// which follow C++'s rules.
extern "C" void __CPROVER_assert(bool, const char *);
extern "C" int g(int x)
{
  return x << 31;
}
extern "C"
{
  int h(int x)
  {
    return x << 31;
  }
}
int main()
{
  int x = 1;
  int y = x << 31;
  __CPROVER_assert(y == g(x), "main");
  __CPROVER_assert(y == h(x), "extern C");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
