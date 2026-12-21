// N5008 [dcl.init.aggr]/1: a class is an aggregate if it has no
// user-declared or inherited constructors, no private/protected
// non-static data members, no virtual functions and no
// virtual/private/protected base classes.  A user-declared (or
// defaulted) DESTRUCTOR does not disqualify it, and
// [expr.type.conv]/1.4 makes `itert{&g}` aggregate-initialize a
// temporary.
//
// A front end that synthesizes default/copy/move constructors for a class
// with a declared destructor must not count those implicit constructors as
// user-declared when deciding whether the class is an aggregate; otherwise
// the braced temporary goes to constructor overload resolution and fails
// ("found no match for symbol 'itert'").
//
// g++/clang++ accept and verify at runtime.
extern "C" void __CPROVER_assert(bool, const char *);

struct nodet
{
  int v;
};

struct itert
{
  nodet *n;
  ~itert()
  {
  }
};

int main()
{
  nodet g{7};
  itert it = itert{&g};
  __CPROVER_assert(it.n == &g, "member set");
  __CPROVER_assert(it.n->v == 7, "value via member");
  return 0;
}
