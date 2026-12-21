extern "C" void __CPROVER_assert(bool, const char *);

// A constructor BODY (or mem-initializer) of a class with a VIRTUAL
// base writes its own member through `this`.  The member's byte offset
// must be computable for the pointer bounds check, for both
// `derived x{7}` and `derived x(7)` (see also
// cpp17_virtual_base_braced_init).  The shape of std::ofstream
// construction (iostreams virtual inheritance), as in dog-fooding
// solver_hardness.cpp.
// g++/clang++ accept and verify at runtime.

struct base
{
  int b;
};

struct derived : virtual base
{
  int d;
  explicit derived(int v) : d(v)
  {
  }
};

int main()
{
  derived x{7}; // braced initialization of a class with a virtual base
  x.b = 2;
  __CPROVER_assert(x.d == 7 && x.b == 2, "braced init with virtual base");
  return 0;
}
