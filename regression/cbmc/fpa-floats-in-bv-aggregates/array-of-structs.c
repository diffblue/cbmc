// A float member of an element of an array of structs, which field
// sensitivity does not split into separate symbols.
struct S
{
  float f;
  int i;
};

int main(void)
{
  struct S a[2];
  unsigned i;
  __CPROVER_assume(i < 2);
  float x;
  __CPROVER_assume(x == x);
  a[i].f = x;
  a[i].i = 1;
  __CPROVER_assert(a[i].f == x, "float member of an array element");
  __CPROVER_assert(a[i].i == 1, "int member of an array element");
  return 0;
}
