extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  _Float16 x = 2, y = -1;
  _Float16 z = __builtin_copysignf16(x, y);
  __CPROVER_assert(z == -2, "copysign");
  __CPROVER_assert(__builtin_copysignf16(y, x) == 1, "copysign positive");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
