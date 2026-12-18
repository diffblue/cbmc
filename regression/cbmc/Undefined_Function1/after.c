void f(int *p);

int main()
{
  int x;
  __CPROVER_assert(x != 5, "x is not 5");
  f(&x);
  return 0;
}
