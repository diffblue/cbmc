// As int.c, with an array of __CPROVER_bool, whose elements are Booleans
// rather than bit-vectors in the array theory.
struct B
{
  __CPROVER_bool b[2];
  int i;
};

int main(void)
{
  struct B s;
  unsigned j;
  __CPROVER_assume(j < 2);
  s.b[j] = 1;
  __CPROVER_assert(s.b[j], "element written");

  struct B t = s;
  __CPROVER_assert(t.b[j], "element of the copy");
  __CPROVER_assert(t.b[1 - j], "element not written");

  return 0;
}
