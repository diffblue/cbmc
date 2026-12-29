// As int.c, with floats, which are FloatingPoint terms with the FPA theory.
struct M
{
  float a[2][2];
  int i;
};

int main(void)
{
  struct M m;
  unsigned j;
  __CPROVER_assume(j < 2);
  m.a[j][1] = 2.0f;
  __CPROVER_assert(m.a[j][1] == 2.0f, "element written");

  struct M n = m;
  __CPROVER_assert(n.a[j][1] == 2.0f, "element of the copy");
  __CPROVER_assert(n.a[j][0] == 2.0f, "element not written");

  return 0;
}
