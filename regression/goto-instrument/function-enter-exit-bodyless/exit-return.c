// goto-instrument --function-exit h inserts a call of h at every exit of
// every function. f leaves through a return statement.
int n;

void h(const char *s)
{
  (void)s;
  ++n;
}

int f(int x)
{
  if(x > 1)
    return x;
  return 1;
}

int main(void)
{
  int r = f(1);
  __CPROVER_assert(n == 1, "f is left once");
  r = f(2);
  __CPROVER_assert(n == 2, "f is left once again");
  return r - 2;
}
