// N5008 [temp.inst], [allocator.requirements]: instantiating
// std::vector<K> requires resolving _Vector_base<K, allocator<K>>'s
// nested typedef _Tp_alloc_type (the allocator rebound to K via
// __gnu_cxx::__alloc_traits::rebind).
//
// Three ingredients are involved: (1) member class templates of
// class template instances; (2) rebind lookup restricted to the right
// scope ([temp.names]/3); (3) push_back, where a deduction variable is
// not resolved by short name through the enclosing template map
// ([temp.deduct.general]/1; see
// cpp17_push_back_after_unordered_set_decl).
//
// g++/clang++ verify at runtime.
extern "C" void __CPROVER_assert(bool, const char *);
#include <unordered_set>
#include <vector>

struct K
{
  unsigned n;
  bool operator==(const K &o) const
  {
    return n == o.n;
  }
};

template <>
struct std::hash<K>
{
  std::size_t operator()(const K &k) const
  {
    return k.n;
  }
};

int main()
{
  std::unordered_set<K> s;
  s.insert(K{1});
  std::vector<K> v;
  v.reserve(2);
  v.push_back(K{7});
  __CPROVER_assert(v[0].n == 7, "vector element after hash-node rebind");
  return 0;
}
