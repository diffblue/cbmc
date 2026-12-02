// GCC's __attribute__((alias("t"))) makes a function declaration another name
// for the function t.
extern "C" int t(int x)
{
  return x + 1;
}

extern "C" int a(int) __attribute__((alias("t")));

int main()
{
  __CPROVER_assert(a(1) == 2, "call through alias runs t");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
