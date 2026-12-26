void use(int);

void f(int *p)
{
  int x;
  int *q = &x;
  use(x);
}
