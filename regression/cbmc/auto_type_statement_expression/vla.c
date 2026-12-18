int main(int argc, char **argv)
{
  int n = argc;
  __CPROVER_assume(n > 0 && n < 10);

  // The initializer declares and assigns a symbol for the array size of its
  // type, which the declared object then has, too.
  __auto_type p = (int(*)[n])0;
  __CPROVER_assert(
    sizeof(*p) == n * sizeof(int), "size of the variable length array");

  // a variably modified type whose size symbol is declared before
  int a[n];
  __auto_type q = &a;
  __CPROVER_assert(sizeof(*q) == n * sizeof(int), "size of a");

  return 0;
}
