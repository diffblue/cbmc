struct M
{
  int a[16][16];
  int i;
};

int main(void)
{
  struct M m;
  unsigned j;
  __CPROVER_assume(j < 16);
  m.a[j][1] = 2;
  unsigned k;
  __CPROVER_assume(k >= sizeof(m.a) && k < sizeof(m.a) + sizeof(m.i));
  // a byte of m.i at a non-constant offset
  ((unsigned char *)&m)[k] = 0;
  __CPROVER_assert(m.a[j][1] == 2, "element unchanged");
  // fails: the other bytes of m.i are nondeterministic
  __CPROVER_assert(m.i == 0, "member updated");
  return 0;
}
