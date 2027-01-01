// A struct whose first two members have no bits
struct empty
{
};

struct leading
{
  struct empty e1;
  struct empty e2;
  int a;
  int b;
};

int main()
{
  struct leading arr[2];
  unsigned i, j;
  __CPROVER_assume(i < 2 && j < 2);
  int x, y;
  arr[i] = (struct leading){{}, {}, x, y};
  struct leading t = arr[j];
  __CPROVER_assert(i != j || t.b == y, "same index");
  return 0;
}
