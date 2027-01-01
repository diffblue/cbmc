// Arrays of size zero have no bits when a union holds a struct that has one,
// or when a union only has such members.
struct gnu
{
  int x;
  char tail[0];
};

union with_struct
{
  struct gnu s;
  int i;
};

union only
{
  char z[0];
};

struct with_union
{
  union only u;
  int k;
};

struct unit
{
  char z[0];
};

struct outer
{
  int x;
  struct unit u;
};

union with_outer
{
  struct outer o;
  int i;
};

union with_struct global;
union with_outer global_outer;

int main()
{
  union with_struct w;
  struct gnu s = {5};
  w.s = s;
  __CPROVER_assert(w.i == 5, "write struct, read int");

  int k;
  global.i = k;
  struct gnu t = global.s;
  __CPROVER_assert(t.x == k, "write int, read struct");

  struct with_union a = {{}, 3};
  struct with_union b = a;
  __CPROVER_assert(b.k == 3, "union without bits");

  global_outer.i = k;
  struct outer o = global_outer.o;
  __CPROVER_assert(o.x == k, "write int, read nested struct");

  __CPROVER_assert(t.x == 0, "nondeterministic");

  return 0;
}
