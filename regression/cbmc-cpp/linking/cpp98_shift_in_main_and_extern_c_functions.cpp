// C++98 [expr.shift]/2: E1 << E2 is E1 (interpreted as a bit pattern)
// left-shifted E2 bit positions, also for a signed E1: 1 << 31 is not
// undefined in C++98 (in C11 it is, 6.5.7/4).  main and the functions with
// C language linkage are C++ functions ([dcl.link]/1), which follow C++'s
// rules.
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
