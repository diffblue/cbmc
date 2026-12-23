#include <stdlib.h>

int quit(void)
{
  exit(0);
  return 0;
}

int check(int v)
{
  __CPROVER_assume(v != 3);
  return v;
}

int main(void)
{
  int c, d;
  int r = 0;
  if(c)
    r = check(1) + quit();
  check(d);
  if(d == 7)
    r = check(d) + check(2);
  return r;
}
