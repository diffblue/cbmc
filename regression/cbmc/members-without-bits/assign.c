// Assignments to members that have no bits, of structs that are elements of
// an array, whose members are then parts of a bit-vector
struct unit
{
  char z[0];
};

struct empty
{
};

struct with_unit
{
  int x;
  struct unit u;
  struct empty e;
};

int main()
{
  struct with_unit arr[2];
  unsigned j;
  __CPROVER_assume(j < 2);
  arr[j].x = 1;
  struct unit u = {};
  arr[j].u = u;
  struct empty e = {};
  arr[j].e = e;
  __CPROVER_assert(arr[j].x == 1, "member without bits");

  __CPROVER_assert(arr[1 - j].x == 1, "nondeterministic");

  return 0;
}
