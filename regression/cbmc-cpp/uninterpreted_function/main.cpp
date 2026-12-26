int __CPROVER_uninterpreted_f(int);

int main()
{
  int x;
  int a = __CPROVER_uninterpreted_f(x);
  int b = __CPROVER_uninterpreted_f(x);
  __CPROVER_assert(a == b, "equal arguments give equal results");
  return 0;
}
