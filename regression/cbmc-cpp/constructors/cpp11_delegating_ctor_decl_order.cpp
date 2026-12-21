// N5008 [class.base.init]/6: a mem-initializer naming the constructor's
// own class makes it a DELEGATING constructor; the target constructor
// is selected by overload resolution and no other member initialization
// takes place.
//
// The delegating constructor is declared BEFORE its target, so recognizing
// the delegation must not depend on the declaration order; the mem-initializer
// names the class's injected-class-name ([class.base.init]/2, [class.pre]).
// Member `c` has no default constructor, so default-initializing the members
// instead of delegating is ill-formed, and the assertions check the values
// set by the target.  goto_programt::instructiont in CBMC's own
// src/goto-programs/goto_program.h has this shape.
//
// g++/clang++ verify at runtime.
extern "C" void __CPROVER_assert(bool, const char *);

struct payloadt
{
  int v;
  explicit payloadt(int x) : v(x)
  {
  }
};

struct S
{
  payloadt c;
  int t;
  S() : S(7) // delegating; declared BEFORE its target
  {
  }
  explicit S(int type) : c(payloadt(type)), t(type)
  {
  }
};

int main()
{
  S i;
  __CPROVER_assert(i.c.v == 7, "member initialized via delegation");
  __CPROVER_assert(i.t == 7, "scalar initialized via delegation");
  return 0;
}
