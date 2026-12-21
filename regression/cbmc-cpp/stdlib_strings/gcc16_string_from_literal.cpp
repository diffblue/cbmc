// libstdc++ 16 constructs a std::string from a `const char *' through the
// member template `_M_construct<bool _Copy>(const char *, size_type)'
// (basic_string.tcc; libstdc++ <= 14 had a non-template overload set).  Each
// of the four same-named _M_construct members has its own out-of-line
// definition, and the instantiation `_M_construct<1>' needs its body.
// cpp_string_literal_const_type builds its strings the same way with the
// headers of gcc 15 and 16.
#include <string>
extern "C" void __CPROVER_assert(bool, const char *);
struct S
{
  std::string s;
  explicit S(const std::string &x) : s(x)
  {
  }
};
int main()
{
  S a("abc");
  __CPROVER_assert(a.s.size() == 3, "string from a literal");
  return 0;
}
