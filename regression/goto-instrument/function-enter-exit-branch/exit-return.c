// goto-instrument --function-exit h inserts a call of h at every exit of
// every function. f and get leave through a return statement.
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

// h changes n after the return value has been set
int get(void)
{
  return n;
}

int main(void)
{
  int r = f(1);
  __CPROVER_assert(n == 1, "f is left once");
  r = f(2);
  __CPROVER_assert(n == 2, "f is left once again");
  int m = get();
  __CPROVER_assert(m == 2 && n == 3, "get returns n from before h is called");
  return r - 2;
}
