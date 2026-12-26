struct S
{
  char c;
  int a[2][3];
};

int main(void)
{
  struct S s, arr[2];
  unsigned i, j, k;
  __CPROVER_assume(i < 2 && j < 2 && k < 3);
  s.a[j][k] = 5;

  // Storing s at a non-constant index makes the decision procedure build a
  // struct from the fields of s, which includes the two-dimensional array.
  arr[i] = s;

  __CPROVER_assert(arr[i].a[j][k] == 5, "stored element");
  __CPROVER_assert(arr[i].a[1][2] == s.a[1][2], "last element");
  __CPROVER_assert(arr[i].a[0][0] == 5, "may fail");

  return 0;
}
