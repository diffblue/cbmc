// Declarations whose types have the same layout as the definitions in
// one-step-lib.c, linked in one step, so that function bodies are still code
// when they are linked (as in the goto binaries that Kani writes).

struct Unit
{
#ifdef _MSC_VER
  // zero-sized, as Rust's () is; MSVC rejects empty structs
  char _[0];
#endif
};
struct Some
{
  const unsigned *_0;
};
struct Option
{
  struct Unit None;
  struct Some Some;
};
struct Pair
{
  unsigned a;
  unsigned char b;
};
struct Callback
{
  int (*f)();
  int n;
};

struct Unit bump(void);
unsigned get_counter(void);
unsigned opt_arg(struct Option p);
struct Pair pair_make(unsigned a);
struct Callback make_callback(void);
int get_made(void);

static unsigned five = 5;
static int options;
struct Option make_some(void)
{
  ++options;
  struct Option o = {.Some = {&five}};
  return o;
}

int main()
{
  bump();
  struct Unit u = bump();
  __CPROVER_assert(get_counter() == 2, "bump called twice");

  __CPROVER_assert(opt_arg(make_some()) == 6, "opt_arg(make_some()) == 6");
  __CPROVER_assert(options == 1, "the argument is evaluated once");

  struct Pair q = pair_make(9);
  __CPROVER_assert(q.a == 9 && q.b == 1, "q.a == 9 && q.b == 1");

  struct Callback c = make_callback();
  __CPROVER_assert(get_made() == 1, "make_callback called once");
  __CPROVER_assert(c.n == 2, "c.n == 2");

  // the conversions must not make every property hold
  __CPROVER_assert(q.a == 8, "q.a == 8");

  return 0;
}
