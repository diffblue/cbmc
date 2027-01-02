int main(void)
{
  unsigned n, m;
  __CPROVER_assume(n >= 1 && n <= 2 && m >= 1 && m <= 2);
  int c[n][m];
  c[0][0] = 5;
  __CPROVER_assert(0, "expected to fail");
  return 0;
}
