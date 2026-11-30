// libstdc++ 16's ranges::sort calls ranges::make_heap(first, last, comp)
// with a comparator that has no default constructor; make_heap's
// `_Comp __comp = {}' cannot be instantiated for it, which, per N5008
// [temp.inst]/12, only matters to a call that leaves the argument out.
#include <algorithm>
#include <vector>
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  std::vector<int> v{3, 1, 2};
  std::ranges::sort(v);
  __CPROVER_assert(v[0] == 1 && v[1] == 2 && v[2] == 3, "sorted");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
