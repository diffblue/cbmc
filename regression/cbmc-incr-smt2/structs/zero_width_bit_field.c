struct S
{
  int a;
  signed : 0;
  int b;
  unsigned : 0;
  int c;
};

int main(void)
{
  struct S s;
  __CPROVER_assume(s.a == 1 && s.b == 2 && s.c == 3);
  __CPROVER_assert(0, "expected to fail");
  return 0;
}
