// [over.ics.list]/5: a brace-init-list converts to
// `std::initializer_list<X>` only if each element converts to X;
// [over.match.list]/1.2: otherwise the non-initializer-list constructors
// of T are tried with the brace-init elements as arguments.
//
// A call site like
//   m.insert({key, val})
// where `m` has overloaded `insert` taking `pair_t&&`,
// `const pair_t&`, AND `initializer_list<pair_t>` must not select the
// `insert(initializer_list<pair_t>)` overload, because neither `key`
// nor `val` converts to `pair_t`.
//
// Instead the list initializes a `pair_t` through a non-explicit
// constructor whose parameter count matches the list size and whose
// parameter types each accept the corresponding element, for a
// reference-to-class target too.  Per [over.ics.rank]/3.2.3 the
// rvalue-ref overload wins over the const-lvalue-ref overload for a
// prvalue brace-init source.

#include <initializer_list>

struct key_t
{
  int x;
};

struct pair_t
{
  key_t first;
  int second;
  pair_t(const key_t &k, int v) : first(k), second(v)
  {
  }
};

struct map_t
{
  // Mirror the libstdc++ `unordered_map::insert` overload set:
  void insert(const pair_t &)
  {
  }
  void insert(pair_t &&)
  {
  }
  void insert(std::initializer_list<pair_t>)
  {
  }
  // The SFINAE-templated overload from libstdc++ would also be
  // present in real code, but template-argument deduction from a
  // brace-init-list fails per [temp.deduct.call]/1, so it doesn't
  // contribute to overload resolution here.
};

int main()
{
  map_t m;
  key_t k;
  int idx = 0;
  // Brace-init-list `{k, idx}` should select either
  // `insert(const pair_t&)` or `insert(pair_t&&)`, NEVER
  // `insert(initializer_list<pair_t>)` (because `k` is a `key_t`,
  // not a `pair_t`).  The rvalue-ref overload is preferred for
  // a prvalue source per [over.ics.rank]/3.2.3.
  m.insert({k, idx});
  return 0;
}
