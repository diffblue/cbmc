static char c[2][3][10];

int main(void)
{
  int n;
  __CPROVER_assume(n == 0 || n == 1);

  char *d = c[n][1];
  d[0] = 'i';
  // false when n == 1
  __CPROVER_assert(n == 0 || c[1][1][0] != 'i', "c[1][1][0] not written");
  return 0;
}
