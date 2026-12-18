static int c[2][3][4];

int main(void)
{
  unsigned n;
  __CPROVER_assume(n < 2);
  c[0][2][0] = 1;
  c[1][2][0] = 2;

  // byte offset n * 48 + 32 into c: c[n][2][0], not c[0][2][n * 12]
  int *d = c[n][2];
  __CPROVER_assert(d[0] == (int)n + 1, "d[0] is c[n][2][0]");
  return 0;
}
