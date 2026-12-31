// A struct with a two-dimensional array member, written at a non-constant
// index, and a byte of the struct written at a non-constant offset.
struct M
{
  int a[2][2];
  int i;
};

int main(void)
{
  struct M m;
  unsigned j;
  __CPROVER_assume(j < 2);
  m.a[j][1] = 2;
  // a byte of m.i
  unsigned k;
  __CPROVER_assume(k >= 16 && k < 20);
  ((unsigned char *)&m)[k] = 0;
  __CPROVER_assert(m.a[j][1] == 2, "element unchanged");
  __CPROVER_assert(m.i == 0, "member updated");
  return 0;
}
