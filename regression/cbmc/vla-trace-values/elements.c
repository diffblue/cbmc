// The trace shows the values of elements of a variable-length array that
// the program writes, starting with the last one.
int main(void)
{
  unsigned n;
  __CPROVER_assume(n >= 2 && n <= 4);
  int b[n];
  b[n - 1] = 5;
  b[0] = 1;
  int x = b[n - 1];
  __CPROVER_assert(n != 4, "expected to fail");
  return 0;
}
