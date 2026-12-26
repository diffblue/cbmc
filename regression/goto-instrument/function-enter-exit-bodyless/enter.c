// goto-instrument --function-enter h inserts a call of h at the start of
// every function. g and k are declared but have no body.
int g(int);
void k(void);

int n;

void h(const char *s)
{
  (void)s;
  ++n;
}

int f(int x)
{
  __CPROVER_assert(n == 2, "f is entered");
  return x;
}

int main(void)
{
  __CPROVER_assert(n == 1, "main is entered");
  int r = f(1);
  __CPROVER_assert(n == 2, "returning does not call h");
  k();
  return g(r);
}
