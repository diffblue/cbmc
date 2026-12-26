int main()
{
  int a[10];
  int v;
  __CPROVER_array_set(a, 5);
  __CPROVER_assert(a[v % 10] == 5, "fill value");
}
