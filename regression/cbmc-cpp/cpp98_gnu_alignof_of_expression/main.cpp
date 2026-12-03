// GCC's __alignof__ of an expression.
int main()
{
  int x = 1;
  __CPROVER_assert(__alignof__(x > 0) == 1, "__alignof__(x > 0)");
  __CPROVER_assert(
    __alignof__(x + 1) == __alignof__(int), "__alignof__(x + 1)");
  __CPROVER_assert(__alignof__ x == __alignof__(int), "__alignof__ x");
  double d = 0;
  __CPROVER_assert(__alignof__(d) == __alignof__(double), "__alignof__(d)");
  __CPROVER_assert(__alignof__(x++) == __alignof__(int), "__alignof__(x++)");
  __CPROVER_assert(x == 1, "the operand is not evaluated");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
