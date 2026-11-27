// An access violation in a header is an error, as anywhere else.
extern "C" void __CPROVER_assert(bool, const char *);
// the path contains "/include/", as library paths do
#include "../cpp_access_checked_in_include_paths/include/default_constructor.hpp"
int main()
{
  holder h;
  __CPROVER_assert(h.e[0].v == 0, "constructed");
  return 0;
}
