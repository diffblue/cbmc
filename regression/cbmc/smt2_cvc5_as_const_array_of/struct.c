struct S
{
  int x;
  char c;
};

int main()
{
  struct S a[4];
  struct S z = {1, 2};
  __CPROVER_array_set(a, z);
  unsigned i;
  __CPROVER_assume(i < 4);
  __CPROVER_assert(a[i].x == 1 && a[i].c == 2, "holds");
  __CPROVER_assert(a[i].x == 2, "fails");
  return 0;
}
