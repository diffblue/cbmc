// goto-instrument --function-enter h --function-exit h inserts a call of h at
// the start and at the end of every function other than h.
int n;

void h(const char *s)
{
  (void)s;
  ++n;
}

// Each call enters and leaves f once, also when f calls itself. With n == 0
// before f(2) is called, f(2) is entered when n becomes 1, f(1) when n becomes
// 2 and f(0) when n becomes 3; f(0) is left when n becomes 4, f(1) when n
// becomes 5 and f(2) when n becomes 6.
int f(int x)
{
  __CPROVER_assert(n == 3 - x, "f is entered once per call");
  if(x > 0)
  {
    int r = f(x - 1);
    __CPROVER_assert(n == 3 + x, "f is left once per call");
    return r + 1;
  }
  return 0;
}

// Leaves through a return statement, a goto to the end, or the end of the
// body.
void paths(int x)
{
  if(x == 0)
    return;
  if(x == 1)
    goto out;
  ++x;
out:;
}

// Never returns, and is not called: the call of h at its end is unreachable.
void spin(void)
{
  for(;;)
  {
  }
}

int main(void)
{
  __CPROVER_assert(n == 1, "main is entered");

  n = 0;
  int r = f(2);
  __CPROVER_assert(r == 2 && n == 6, "f(2) returns 2");

  int x;
  __CPROVER_assume(0 <= x && x <= 2);
  n = 0;
  paths(x);
  __CPROVER_assert(n == 2, "paths is entered and left once on each path");

  void (*fp)(int) = paths;
  n = 0;
  fp(x);
  __CPROVER_assert(
    n == 2, "a call through a function pointer enters and leaves once");
  return 0;
}
