#include <forward_list>
#include <type_traits>
#include <utility>
#include <vector>

template <class K, class V>
struct list_map : std::forward_list<std::pair<K, V>>
{
};

template <class D, class M>
struct tree
{
  M *named = nullptr;
  int id = 0;
};

// naming list_map<int, node> while node is defined, as CBMC's irept does
struct node : tree<node, list_map<int, node>>
{
};

int main()
{
  static_assert(std::is_copy_assignable<node>::value, "node");
  static_assert(
    std::is_copy_assignable<std::pair<int, node>>::value, "pair<int, node>");
  node n;
  n.id = 3;
  std::vector<std::pair<bool, node>> v(1);
  v[0] = {true, n};
  std::pair<int, node> p, q;
  q.second.id = 4;
  p = q;
  __CPROVER_assert(v[0].first && v[0].second.id == 3, "pair<bool, node>");
  __CPROVER_assert(p.second.id == 4, "pair<int, node>");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
