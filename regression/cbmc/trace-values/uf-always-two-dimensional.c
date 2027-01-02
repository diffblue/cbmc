// With --arrays-uf-always, the trace shows the values of a two-dimensional
// array that its initialisation and updates at symbolic indices determine,
// via a copy of the enclosing struct. The model determines no element of u.
struct s
{
  int a[2][3];
};

int main(void)
{
  struct s x = {{{1, 2, 3}, {4, 5, 6}}};
  int u[2][2];
  unsigned i, j;
  __CPROVER_assume(i > 0 && i < 2 && j > 1 && j < 3);
  x.a[i][j] = 10;
  x.a[j - i - 1][i] = 11;
  struct s y = x;
  __CPROVER_assert(y.a[1][2] + y.a[0][1] != 21, "expected to fail");
  return 0;
}
