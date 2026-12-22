void foo(int *p) __CPROVER_assigns(*p);

int main()
{
  int *p;
  {
    int x;
    p = &x;
  }
  foo(p);
  return 0;
}
