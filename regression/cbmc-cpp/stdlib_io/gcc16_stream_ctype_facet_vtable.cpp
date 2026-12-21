// libstdc++ 16's basic_ostream::widen -> ctype<char>::widen ->
// `this->do_widen(__c)' (locale_facets.h line 887): with gcc 16's <locale>
// the insertion widens through the "C" locale's ctype<char> facet, which
// makes the virtual call through the facet's vtable pointer unless its
// _M_widen cache is filled.  With gcc 11-15 the insertion takes another
// path.
#include <iomanip>
#include <sstream>
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  std::stringstream ss;
  ss << std::setw(4) << 7;
  int reached = 1;
  __CPROVER_assert(reached == 1, "setw inserter converts");
  __CPROVER_assert(reached == 2, "WRONG (must FAIL)");
  return 0;
}
