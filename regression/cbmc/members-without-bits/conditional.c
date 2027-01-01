// Conditionals between structs that have arrays as members, where one of the
// operands is an element of an array of structs, whose members are then parts
// of a bit-vector.
struct gnu
{
  int x;
  char z[0];
};

struct one
{
  int x;
  char z[1];
};

int main()
{
  struct gnu arr[2];
  unsigned j;
  __CPROVER_assume(j < 2);
  arr[j].x = 1;
  _Bool b;

  struct gnu s = {2};
  struct gnu t = b ? s : arr[j];
  struct gnu u = b ? arr[j] : s;
  __CPROVER_assert(t.x + u.x == 3, "array of size zero");

  struct one arr1[2];
  arr1[j].x = 3;
  arr1[j].z[0] = 4;
  struct one s1 = {5, {6}};
  struct one t1 = b ? s1 : arr1[j];
  struct one u1 = b ? arr1[j] : s1;
  __CPROVER_assert(t1.z[0] + u1.z[0] == 10, "array of size one");

  __CPROVER_assert(t.x == 2, "nondeterministic");

  return 0;
}
