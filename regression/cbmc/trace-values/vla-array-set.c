// The trace shows the value of a variable-length array, which the array
// decision procedure handles, that __CPROVER_array_set sets.
int main(void)
{
  unsigned n;
  __CPROVER_assume(n > 1 && n < 4);
  int b[n];
  __CPROVER_array_set(b, 7);
  __CPROVER_assert(n != 3, "expected to fail");
  return 0;
}
