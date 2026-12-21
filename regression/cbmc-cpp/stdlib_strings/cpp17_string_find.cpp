// std::string::find(char) calls char_traits<char>::find, which calls
// __builtin_memchr.  Verifying it needs a memchr model (C23 7.26.5.2) that
// returns a pointer into the searched object: with a havocked memchr, the
// pointer subtraction `__p - __data' inside basic_string::find fails the
// pointer checks.
// g++/clang++ accept and verify at runtime.
#include <string>
extern "C" void __CPROVER_assert(bool, const char *);

int main()
{
  std::string s = "ab";
  __CPROVER_assert(s.find('b') == 1, "find locates the character");
  __CPROVER_assert(
    s.find('z') == std::string::npos, "absent character yields npos");
  return 0;
}
