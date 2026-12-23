// N5008 [temp.inst]/2, [temp.deduct.general]/8: merely naming
// std::unordered_set<K>* must not affect the later instantiation of
// std::vector<K>::push_back.
//
// Naming std::unordered_set<K> makes std::hash be matched against the
// partial specialization hash<vector<bool, _Alloc>> (stl_bvector.h).  That
// pattern's own _Alloc is a deduction variable without a value; it must not
// be resolved by name through the enclosing unordered_set instantiation's
// _Alloc = allocator<K> ([temp.deduct.general]/1: deduction starts from a
// clean slate).  Doing so would instantiate a hybrid
// vector<bool, allocator<K>> and could affect the later vector<K>.
//
// g++/clang++ accept and verify at runtime.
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
  std::unordered_set<K> *sp = nullptr; // a mere mention, no object
  (void)sp;
  std::vector<K> v;
  v.push_back(K{7});
  __CPROVER_assert(v[0].n == 7, "vector element usable");
  return 0;
}
