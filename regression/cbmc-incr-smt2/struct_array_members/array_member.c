struct S
{
  int a[2];
};

int main(void)
{
  struct S s;
  __CPROVER_assume(s.a[0] == 1 && s.a[1] == 2);
  __CPROVER_assert(0, "fail");
  return 0;
}
