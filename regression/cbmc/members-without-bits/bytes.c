// Reading the bytes of a struct whose members include an array of size zero
struct gnu
{
  int x;
  char tail[0];
};

int main()
{
  struct gnu s = {5};
  int *p = (int *)&s;
  __CPROVER_assert(*p == 5, "read as int");

  int a[2] = {6, 7};
  struct gnu t = *(struct gnu *)&a[1];
  __CPROVER_assert(t.x == 7, "read as struct");

  unsigned i;
  __CPROVER_assume(i < sizeof(int));
  __CPROVER_assert(((char *)&s)[i] == 0, "nondeterministic");

  return 0;
}
