// An alias declared before its target: both names denote the same function.
extern "C" int a(int) __attribute__((alias("t")));
extern "C" int t(int x)
{
  return x + 1;
}
int main()
{
  int (*p)(int) = a;
  __CPROVER_assert(p == &t, "same address");
  __CPROVER_assert(p(1) == 2, "call through pointer to alias");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
