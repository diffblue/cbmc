// Each call of f has its own local; f evaluates an expression with
// unordered evaluations of its own, so its accesses to local are checked.
// The two calls of f write different objects, so there is no conflict.
int a, b, c;
int *q = &c;
int f(int *p, int v)
{
  int local;
  *p = v;
  return (local = v) + *q;
}
int main(void)
{
  return f(&a, 1) + f(&b, 2);
}
