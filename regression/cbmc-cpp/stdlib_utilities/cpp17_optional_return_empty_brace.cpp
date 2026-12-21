// N5008 [stmt.return]/2 + [dcl.init.list]/3.5: `return {};` in a
// function returning a class type VALUE-INITIALIZES the result object
// (the default constructor runs).
//
// For std::optional the empty braced-init-list must therefore not go to
// converting-constructor overload resolution, where the _Requires SFINAE
// default template argument of optional(_Up&&) has no type to deduce
// from; the returned temporary is value-initialized, so an optional built
// this way is empty.  Found dog-fooding src/goto-programs/goto_trace.cpp.
extern "C" void __CPROVER_assert(bool, const char *);
#include <optional>

class C
{
public:
  int data;
};

static std::optional<C> f(bool b)
{
  if(b)
    return C{7};
  return {};
}

int main()
{
  auto o = f(true);
  __CPROVER_assert(o.has_value() && o->data == 7, "engaged value");
  auto e = f(false);
  __CPROVER_assert(!e.has_value(), "return {} is disengaged");
  return 0;
}
