extern "C" void __CPROVER_assert(bool, const char *);

// N5008 [dcl.init.list]/3.7 + [class.mi]: direct-list-initialization of
// a class with a VIRTUAL base selects and calls its constructor,
// exactly like the parenthesized form.  Constructor bodies that write
// members through `this` in such a class are covered by
// cpp17_virtual_base_ctor_member_write.
// g++/clang++ accept and verify at runtime.

struct base
{
  int b;
};

struct derived : virtual base
{
  int d;
  derived()
  {
  }
};

int main()
{
  derived x{}; // braced initialization of a class with a virtual base
  x.d = 7;
  x.b = 2;
  __CPROVER_assert(x.d == 7 && x.b == 2, "braced init with virtual base");
  return 0;
}
