// With --arrays-uf-always, the trace shows the values of a one-dimensional
// array that its initialisation and an update at a symbolic index determine,
// via a copy of the enclosing struct. The model determines no element of u.
struct s
{
  int a[3];
};

int main(void)
{
  struct s x = {{5, 6, 7}};
  int u[2];
  unsigned i;
  __CPROVER_assume(i > 0 && i < 2);
  x.a[i] = 10;
  struct s y = x;
  __CPROVER_assert(y.a[1] != 10, "expected to fail");
  return 0;
}
