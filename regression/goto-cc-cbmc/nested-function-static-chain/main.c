// Compiled to a goto binary, which is then linked with lib.c: the static chain
// of the nested function must survive both.
int call(int (*f)(void));

int outer(int n, int (*parent)(void))
{
  int x = n;

  int get(void)
  {
    return x;
  }

  if(n == 0)
    return call(parent);
  return outer(n - 1, get) + get();
}

int zero(void)
{
  return 0;
}

int main(void)
{
  __CPROVER_assert(
    outer(1, zero) == 2, "x of the activation that took the address");
  return 0;
}
