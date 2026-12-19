int __CPROVER_uninterpreted_f(int);
int __CPROVER_uninterpreted_g(int *);

int main()
{
  char c;
  int i = c;
  __CPROVER_assert(
    __CPROVER_uninterpreted_f(c) == __CPROVER_uninterpreted_f(i),
    "the argument is converted to int");

  int a[2];
  __CPROVER_assert(
    __CPROVER_uninterpreted_g(a) == __CPROVER_uninterpreted_g(&a[0]),
    "the array is converted to a pointer");
  return 0;
}
