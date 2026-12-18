static char c[2][3][10];

int main(void)
{
  int n;
  __CPROVER_assume(n == 0 || n == 1);

  // byte offset n * 30 + 10 into c: c[n][1][0], not c[0][1][n * 30]
  char *d = c[n][1];
  d[0] = 'i';
  __CPROVER_assert(c[n][1][0] == 'i', "c[n][1][0] written");
  __CPROVER_assert(n == 0 || c[0][1][0] == 0, "c[0][1] untouched when n == 1");
  return 0;
}
