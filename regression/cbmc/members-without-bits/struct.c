// Arrays of size zero (a GNU extension) and flexible array members have no
// bits when a struct is encoded as a bit-vector.
struct flexible
{
  int x;
  char tail[];
};

struct gnu
{
  int a;
  char z[0];
  int b;
};

struct empty
{
};

struct leading
{
  struct empty e;
  char z[0];
  int a;
  int b;
};

struct unit
{
  char z[0];
};

struct gnu make(int a, int b)
{
  struct gnu g = {a, {}, b};
  return g;
}

int main()
{
  struct flexible f = {1};
  __CPROVER_assert(f.x == 1, "flexible array member");

  struct gnu g = make(2, 3);
  struct gnu h = g;
  __CPROVER_assert(h.a == 2 && h.b == 3, "array of size zero");

  struct leading l = {{}, {}, 4, 5};
  struct leading m = l;
  __CPROVER_assert(m.a == 4 && m.b == 5, "leading members without bits");

  struct unit u = {};
  struct unit v = u;

  int y;
  __CPROVER_assert(h.b == y, "nondeterministic");

  return 0;
}
