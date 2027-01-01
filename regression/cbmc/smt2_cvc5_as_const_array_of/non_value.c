int main()
{
  int a[4];
  int v;
  __CPROVER_array_set(a, v);
  unsigned i;
  __CPROVER_assume(i < 4);
  __CPROVER_assert(a[i] == v, "holds");
  return 0;
}
