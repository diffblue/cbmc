// The trace shows all elements of a two-dimensional variable-length array.
int main(void)
{
  unsigned n, m;
  __CPROVER_assume(n >= 1 && n <= 2 && m >= 2 && m <= 3);
  int c[n][m];
  for(unsigned i = 0; i < n; ++i)
    for(unsigned j = 0; j < m; ++j)
      c[i][j] = (int)(10 * i + j);
  int z = c[n - 1][0];
  __CPROVER_assert(n != 2 || m != 3, "expected to fail");
  return 0;
}
