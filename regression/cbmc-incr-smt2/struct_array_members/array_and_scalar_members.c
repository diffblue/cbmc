struct S
{
  int a[2][3];
  int i;
};

int main(void)
{
  struct S s = {{{1, 2, 3}, {4, 5, 6}}, 7};
  unsigned j;
  __CPROVER_assume(j == 1);
  s.a[j][2] = 10;
  struct S t = s;
  __CPROVER_assert(t.a[j][2] + t.i != 17, "expected to fail");
  return 0;
}
