// Declarations as Kani generates them for Rust's extern "C" functions: the
// types have the same layout as the C definitions, but are not the same C
// types.

// Rust's (), and the None variant of an Option<&u32>
struct Unit
{
#ifdef _MSC_VER
  // zero-sized, as Rust's () is; MSVC rejects empty structs
  char _[0];
#endif
};
// Option<&u32>: None has no data, Some wraps the pointer
struct Some
{
  const unsigned *_0;
};
struct Option
{
  struct Unit None;
  struct Some Some;
};
// #[repr(C)] struct Pair { a: u32, b: u8 }
struct Pair
{
  unsigned a;
  unsigned char b;
};
// #[repr(transparent)] struct Wrapper(u32)
struct Wrapper
{
  unsigned _0;
};
// #[repr(C)] enum Color { Red, Green, Blue }
union Color_cases
{
#ifdef _MSC_VER
  char _[0];
#endif
};
struct Color
{
  unsigned case_;
  union Color_cases cases;
};

struct Unit bump(void);
unsigned get_counter(void);
unsigned opt_arg(struct Option p);
struct Option opt_ret(const unsigned *p, int null);
unsigned pair_sum(struct Pair p);
struct Pair pair_make(unsigned a);
unsigned twice(struct Wrapper x);
struct Color next_color(struct Color c);

int main()
{
  bump();
  struct Unit u = bump();
  __CPROVER_assert(get_counter() == 2, "get_counter() == 2");

  unsigned five = 5;
  struct Option some = {.Some = {&five}};
  struct Option none = {.Some = {0}};
  __CPROVER_assert(opt_arg(some) == 6, "opt_arg(some) == 6");
  __CPROVER_assert(opt_arg(none) == 0, "opt_arg(none) == 0");

  __CPROVER_assert(
    opt_ret(&five, 0).Some._0 == &five, "opt_ret(&five, 0).Some._0 == &five");
  __CPROVER_assert(
    opt_ret(&five, 1).Some._0 == 0, "opt_ret(&five, 1).Some._0 == 0");

  struct Pair p = {3, 4};
  __CPROVER_assert(pair_sum(p) == 7, "pair_sum(p) == 7");
  struct Pair q = pair_make(9);
  __CPROVER_assert(q.a == 9 && q.b == 1, "q.a == 9 && q.b == 1");

  struct Wrapper w = {21};
  __CPROVER_assert(twice(w) == 42, "twice(w) == 42");

  struct Color blue = {2};
  __CPROVER_assert(next_color(blue).case_ == 0, "next_color(blue).case_ == 0");

  // the conversions must not make every property hold
  __CPROVER_assert(opt_arg(some) == 5, "opt_arg(some) == 5");

  return 0;
}
