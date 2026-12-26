int main(int argc, char **argv)
{
  int n = argc;
  __CPROVER_assume(n > 0 && n < 10);
  // as for __auto_type, the array size is computed before the declaration
  auto p = (int(*)[n])0;
  __CPROVER_assert(sizeof(*p) == n * sizeof(int), "size of the array");
  return 0;
}
