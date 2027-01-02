typedef int T;

int main(void)
{
  int n;
  __CPROVER_assume(n >= 0 && n <= 2);
  int r = 0;

  if(n == 2)
    goto l;

  switch(n)
  {
  case 0:
    int x = 10;
    r = x;
    break;
  default:
  T:
    int y = 20;
    r = y;
  }

l:
  int z = r;
  __CPROVER_assert(n == 2 ? z == 0 : n == 1 ? z == 20 : z == 10, "z");
  return 0;
}
