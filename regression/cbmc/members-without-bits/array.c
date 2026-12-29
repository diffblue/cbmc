// Arrays of structs whose members include an array of size zero
struct gnu
{
  int x;
  char tail[0];
};

int main()
{
  struct gnu a[3];
  unsigned i;
  __CPROVER_assume(i < 3);
  a[i].x = 7;
  __CPROVER_assert(a[i].x == 7, "symbolic index");

  struct gnu b[2] = {{1}, {2}};
  struct gnu c[2];
  c[0] = b[1];
  c[1] = b[0];
  __CPROVER_assert(c[0].x == 2 && c[1].x == 1, "copy");

  __CPROVER_assert(a[0].x == 7, "nondeterministic");

  return 0;
}
