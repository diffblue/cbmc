// A Rust callback, which takes an Option<&u32>, called from C through a
// function pointer that takes a const unsigned *.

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

unsigned plus_one(struct Option p)
{
  return p.Some._0 ? *p.Some._0 + 1 : 0;
}

unsigned apply(unsigned (*f)(struct Option), struct Option p);

int main()
{
  unsigned one = 1;
  struct Option some = {.Some = {&one}};
  struct Option none = {.Some = {0}};
  __CPROVER_assert(apply(plus_one, some) == 2, "apply(plus_one, some) == 2");
  __CPROVER_assert(apply(plus_one, none) == 0, "apply(plus_one, none) == 0");
  __CPROVER_assert(apply(plus_one, some) == 1, "apply(plus_one, some) == 1");
  return 0;
}
