// Mutually recursive nested functions that use a variable of the enclosing
// function, called directly and through a pointer.
int main(void)
{
  int base = 100;

  auto int even(int);

  int odd(int n)
  {
    return n == 0 ? 0 : even(n - 1) + base;
  }

  int even(int n)
  {
    return n == 0 ? 1 : odd(n - 1) - base;
  }

  int (*p)(int) = even;
  __CPROVER_assert(even(2) == 1, "even(2)");
  __CPROVER_assert(p(3) == -100, "even(3) via pointer");
  return 0;
}
