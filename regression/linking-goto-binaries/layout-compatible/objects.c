// A Rust static declared in an extern "C" block, with the layout of the C
// definition but not its type.

struct Pair
{
  unsigned a;
  unsigned char b;
};
extern struct Pair g_pair;

struct Unit
{
#ifdef _MSC_VER
  // zero-sized, as Rust's () is; MSVC rejects empty structs
  char _[0];
#endif
};
struct Some
{
  unsigned *_0;
};
struct Option
{
  struct Unit None;
  struct Some Some;
};
extern struct Option g_ptr;

int main()
{
  __CPROVER_assert(
    g_pair.a == 7 && g_pair.b == 3, "g_pair.a == 7 && g_pair.b == 3");
  g_pair.a = 8;
  __CPROVER_assert(g_pair.a == 8, "g_pair.a == 8");
  struct Pair *p = &g_pair;
  p->b = 9;
  __CPROVER_assert(g_pair.b == 9, "g_pair.b == 9");

  unsigned x;
  __CPROVER_assert(g_ptr.Some._0 == 0, "g_ptr.Some._0 == 0");
  g_ptr.Some._0 = &x;
  __CPROVER_assert(g_ptr.Some._0 == &x, "g_ptr.Some._0 == &x");

  __CPROVER_assert(g_pair.a == 7, "g_pair.a == 7");

  return 0;
}
