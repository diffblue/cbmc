// An access violation in a header is an error, as anywhere else.
extern "C" void __CPROVER_assert(bool, const char *);
// the path contains "/include/", as library paths do
#include "../cpp_access_checked_in_include_paths/include/static_member.hpp"
int main()
{
  counter c;
  __CPROVER_assert(peek(c) == c.get(), "peek");
  return 0;
}
