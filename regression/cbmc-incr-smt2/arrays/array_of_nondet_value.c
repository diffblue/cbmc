int main()
{
  int a[10];
  unsigned v;
  int x;
  __CPROVER_array_set(a, x);
  __CPROVER_assert(a[v % 10] == x, "fill value");
}
