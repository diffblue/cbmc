struct S
{
  int x;
  int y;
};

int main()
{
  int a[4], b[4];
  if(__CPROVER_equal(a, b))
  {
    __CPROVER_assert(a[2] == b[2], "elements of equal arrays");
  }
  else
  {
    __CPROVER_assert(a[2] == b[2], "elements of arrays that differ");
    __CPROVER_assert(
      a[0] != b[0] || a[1] != b[1] || a[2] != b[2] || a[3] != b[3],
      "arrays that differ have an element that differs");
  }

  struct S s[4], t[4];
  __CPROVER_assume(__CPROVER_equal(s, t));
  __CPROVER_assert(s[1].y == t[1].y, "members of equal arrays");

  return 0;
}
