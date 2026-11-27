extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  const char *orig = "some task";
  int a = __builtin_constant_p(orig);
  int b = __builtin_constant_p("some other name");
  int n = 3;
  int c = __builtin_constant_p(n + 1);
  __CPROVER_assert(a == 0 || a == 1, "pointer variable");
  __CPROVER_assert(b == 1, "string literal");
  __CPROVER_assert(__builtin_constant_p(42) == 1, "integer literal");
  __CPROVER_assert(c == 0 || c == 1, "integer expression");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
