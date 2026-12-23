// [over.match.list]/1.1: when T has a non-explicit `initializer_list<U>`
// constructor whose extra parameters all have default values, a
// brace-init-list is passed to it AS A WHOLE (a single argument of type
// `initializer_list<U>`), not expanded into one argument per element.
// So
//   std::vector<X>{x1, x2}
// matches `vector(initializer_list<X>, const allocator&)` although no
// `vector(X, X, ...)` constructor exists.
//
// Instantiating std::vector<X> also converts its constexpr member
// function _S_use_relocate(), which must be a function with a body.

extern "C" void __CPROVER_assert(bool, const char *);

#include <utility>
#include <vector>

struct symbol_exprt
{
  int x;
  symbol_exprt() : x(0)
  {
  }
};

void take_vec(std::vector<symbol_exprt>)
{
}

int main()
{
  symbol_exprt s;

  // The functional-cast brace-init form `T{x}` of a non-POD class
  // type with an `initializer_list<X>` ctor (here, `vector`):
  // [over.match.list]/1.1 picks the `initializer_list<X>` ctor.
  take_vec(std::vector<symbol_exprt>{std::move(s)});

  // Vector declarations with brace-init exercise the same code path.
  std::vector<symbol_exprt> v1{symbol_exprt()};

  // Brace-init with multiple elements of the value_type.
  symbol_exprt s2, s3;
  std::vector<symbol_exprt> v2{symbol_exprt(), std::move(s2), std::move(s3)};

  __CPROVER_assert(v1.size() == 1, "one element");
  __CPROVER_assert(v2.size() == 3, "three elements");
  __CPROVER_assert(v2.size() != 3, "WRONG (must FAIL)");
  return 0;
}
