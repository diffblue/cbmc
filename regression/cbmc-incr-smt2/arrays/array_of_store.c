int main()
{
  int a[4];
  unsigned i;
  __CPROVER_assume(i < 4);
  __CPROVER_array_set(a, 1);
  a[i] = 2;
  __CPROVER_assert(a[i] == 2, "stored element");
  __CPROVER_assert(a[(i + 1) % 4] == 1, "untouched element");
  __CPROVER_array_set(a, 3);
  __CPROVER_assert(a[i] == 3, "overwritten element");
}
