// C++11 [associative.reqmts.general]/36, [map.cons]/3: std::map's
// initializer_list constructor inserts all pairs; [map.access] at() returns a
// reference to the mapped value.  `auto m = ...` constructs m from the
// materialized temporary with the move constructor
// ([dcl.init.general]/16.6.2); a bitwise copy followed by the temporary's
// destructor would free the tree nodes m still references.  Found while
// reducing the abstract_environment inverse_operations map (this facet
// reproduces standalone).  g++/clang++ accept and verify at runtime.
#include <map>
extern "C" void __CPROVER_assert(bool, const char *);

int main()
{
  auto m = std::map<int, int>{{1, 2}, {3, 4}};
  __CPROVER_assert(m.at(1) == 2 && m.at(3) == 4, "map braced pairs");
  return 0;
}
