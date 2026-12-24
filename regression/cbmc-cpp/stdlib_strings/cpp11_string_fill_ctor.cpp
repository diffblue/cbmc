// std::string fill construction std::string(n, c).
//
// std::string s(3, 'x') dispatches to
// basic_string<char>::_M_construct(size_type, _CharT).  For the explicitly
// instantiated basic_string<char>, that out-of-line member must get the body
// of the out-of-line definition whose signature (parameter arity) matches
// it, together with that definition's parameter names ([dcl.fct]/3), not the
// body of the input-iterator _M_construct (which refers to `__beg`) found by
// a base-name-only match.  With the wrong body the conversion fails and the
// constructor is a no-op (both size() and the characters are wrong).
// N5008 [basic.scope.scope]/4, [dcl.fct]/3.

#include <string>

int main()
{
  std::string s(3, 'x');

  __CPROVER_assert(s.size() == 3, "size() == 3");
  __CPROVER_assert(s[0] == 'x', "s[0] == 'x'");

  return 0;
}
