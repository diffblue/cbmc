// With --arrays-uf-always, the trace shows the values of a three-dimensional
// array that its initialisation and an update at symbolic indices determine,
// via a copy of the enclosing struct. The model determines no element of u.
struct s
{
  int a[2][2][2];
};

int main(void)
{
  struct s x = {{{{1, 2}, {3, 4}}, {{5, 6}, {7, 8}}}};
  int u[2][2][2];
  unsigned i, j;
  __CPROVER_assume(i > 0 && i < 2 && j < 1);
  x.a[i][j][i] = 10;
  struct s y = x;
  __CPROVER_assert(y.a[1][0][1] != 10, "expected to fail");
  return 0;
}
