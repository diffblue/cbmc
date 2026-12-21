// N5008 [temp.inst]/2, [dcl.typedef], [depr.meta.types]/4.
//
// `std::string s("ab");` -- constructing a std::string from a string literal
// via its `basic_string(const _CharT*, const _Alloc&)` constructor.
//
// basic_string<char> declares the member typedef `const_reverse_iterator`
// (`reverse_iterator<const_iterator>`), whose definition would drive the C++20
// iterator-concept chain.  Per [temp.inst]/2 and [dcl.typedef], naming the
// member typedef forms its (possibly incomplete) aliased type but does not
// require the aliased template's *definition*, so every later member,
// including the constructors, is still declared.  The class has user-declared
// constructors and so is not a POD ([depr.meta.types]/4), and `s("ab")` must
// select the `const char *` constructor rather than a `char[3]` ->
// `basic_string` conversion.

#include <string>

int main()
{
  std::string s("ab");
  __CPROVER_assert(s.size() == 2, "string built from literal has size 2");
  return 0;
}
