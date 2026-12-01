typedef int T;

int main(void)
{
  int n;
  __CPROVER_assume(n >= 0 && n <= 3);
  int r = 0;

  switch(n)
  {
  case 0:
    r = 1;
  default:
  }

  switch(n)
  {
  case 1:
    r += 2;
  case 2:
  }

  {
    if(n == 3)
      goto l2;
    r += 10;
  l1:
  l2:
  }

  {
    goto T;
    r = 100;
  T:
  }

  __CPROVER_assert(
    r == (n == 0 ? 11 : n == 1 ? 12 : n == 2 ? 10 : 0), "labels at block end");
  return 0;
}
