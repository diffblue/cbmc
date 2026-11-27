#include <unordered_map>
#include <unordered_set>
extern "C" void __CPROVER_assert(bool, const char *);
int main()
{
  // libstdc++'s _Insert brings _Insert_base's insert(const value_type &)
  // in with `using __base_type::insert;' next to its own
  // insert(value_type &&)
  std::unordered_set<int> set;
  const int one = 1;
  set.insert(one);
  __CPROVER_assert(set.size() == 1 && set.count(1) == 1, "set: lvalue");
  std::unordered_map<int, int> map;
  const std::pair<const int, int> entry{2, 3};
  map.insert(entry);
  __CPROVER_assert(map.size() == 1 && map.at(2) == 3, "map: lvalue");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
