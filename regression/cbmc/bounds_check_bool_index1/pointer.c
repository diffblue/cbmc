struct S
{
  __CPROVER_bool b[3];
};

int main()
{
  struct S s;
  struct S *p = &s;
  int i;
  __CPROVER_assume(i == 3);
  __CPROVER_bool x = p->b[i];
}
