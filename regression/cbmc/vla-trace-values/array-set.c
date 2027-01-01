// The trace shows all elements of a variable-length array whose size the
// model determines.
int main(void)
{
  unsigned n;
  __CPROVER_assume(n >= 2 && n <= 3);
  int b[n];
  __CPROVER_array_set(b, 7);
  __CPROVER_assert(n != 3, "expected to fail");
  return 0;
}
