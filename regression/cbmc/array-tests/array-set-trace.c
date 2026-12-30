// The trace shows the values of an array that __CPROVER_array_set sets and
// that is then written at a symbolic index.
int main(void)
{
  int a[4];
  __CPROVER_array_set(a, 7);
  unsigned i;
  __CPROVER_assume(i == 2);
  a[i] = 5;
  __CPROVER_assert(a[i] != 5, "expected to fail");
  return 0;
}
