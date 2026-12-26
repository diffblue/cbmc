// goto-instrument --function-exit h inserts a call of h at every exit of
// every function. g and k are declared but have no body.
int g(int);
void k(void);

int n;

void h(const char *s)
{
  (void)s;
  ++n;
}

void f(void)
{
  __CPROVER_assert(n == 0, "f is not yet left");
}

int main(void)
{
  f();
  __CPROVER_assert(n == 1, "f is left");
  k();
  return g(n);
}
