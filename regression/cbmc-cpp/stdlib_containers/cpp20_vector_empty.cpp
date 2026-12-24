// Verification of an empty std::vector that must not be vacuous.
//
// Instantiating std::vector<int> elaborates its member iterator typedefs
//   typedef __gnu_cxx::__normal_iterator<pointer, vector>       iterator;
//   typedef __gnu_cxx::__normal_iterator<const_pointer, vector> const_iterator;
//   typedef std::reverse_iterator<const_iterator> const_reverse_iterator;
// The first two are *self-referential* (their type names the enclosing,
// still-incomplete `vector`) and cannot be eagerly instantiated at that point.
// [temp.inst]/2 and [dcl.typedef]: a member typedef declares the member and
// forms the alias without instantiating the aliased template's definition, and
// a typedef-name may denote an incomplete type. So the sibling
// `const_reverse_iterator` (and other uses) must still resolve
// `const_iterator`, and the assertion below must be present and checked. If
// `const_iterator` were unknown, the enclosing statement would be lost and the
// assertion with it, giving a vacuous SUCCESS.
#include <vector>
int main()
{
  std::vector<int> v;
  __CPROVER_assert(v.size() == 0, "empty vector has size 0");
  return 0;
}
