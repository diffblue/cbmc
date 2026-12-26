struct S
{
  int a;
  int b;
};

int main()
{
  int x = 123;
  int *p; // unconstrained
  if(p == &x)
    __CPROVER_assert(*p == 123, "object address"); // passes

  struct S s;
  s.a = 1;
  s.b = 2;
  int *q = &s.b;
  __CPROVER_assert(*q == 2, "field address"); // passes

  int array[3];
  array[0] = 4;
  array[1] = 5;
  int *r = &array[1];
  __CPROVER_assert(*r == 5, "element address"); // passes

  __CPROVER_assert(p != &x, "may alias"); // fails
}
