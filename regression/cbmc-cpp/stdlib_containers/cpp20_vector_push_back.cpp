// Verification of a *populated* std::vector that must not be vacuous.
//
// push_back grows the buffer through _M_realloc_insert, which computes the
// insertion offset with __gnu_cxx::operator-(__normal_iterator,
// __normal_iterator) -> __lhs.base() - __rhs.base().  That requires the
// instantiated iterator type __normal_iterator<pointer, vector> to actually
// have its member functions (base(), operator*, operator++, ...).
//
// During std::vector<int> elaboration the iterator instance is completed while
// it (and the enclosing vector) are still incomplete: the C++20 member alias
//   using iterator_concept = std::__detail::__iter_concept<_Iterator>;
// reaches back through the incomplete iterator via the iterator-concept
// machinery and cannot be elaborated yet.  Per [temp.inst]/2 and
// [dcl.typedef], that member typedef declares the member and forms the aliased
// type but does not require the aliased template's *definition*; a typedef-name
// may denote an incomplete type.  The rest of the class body, crucially the
// member *functions* operator*/base/..., must therefore still be instantiated.
// Without them operator- could not find base(), and `v.size()` after
// push_back would be unconstrained, so the assertions below would be either
// violated or vacuous.
//
// With the class body complete, the populated vector verifies: size and stored
// element value are exact.
#include <vector>

int main()
{
  std::vector<int> v;
  v.push_back(7);
  __CPROVER_assert(v.size() == 1, "size is 1 after one push_back");
  __CPROVER_assert(v[0] == 7, "stored element value is exact");
  return 0;
}
