struct S
{
  __CPROVER_bool b[2][2];
};

int main(void)
{
  struct S s;
  unsigned j;
  __CPROVER_assume(j == 1);
  s.b[j][0] = 1;
  __CPROVER_assert(0, "fail");
  return 0;
}
