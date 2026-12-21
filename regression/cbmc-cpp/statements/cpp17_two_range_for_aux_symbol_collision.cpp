// [stmt.ranged]: each range-based for has its own auxiliary variables
// (`__range`/`__begin`/`__end`), so two range-based fors in the same
// function with different element types each deduce their loop
// variable's `auto` from their own iterator.  The first loop's elements
// are `elem_t` and the second loop's are `pair_t`, so `entry.first` in
// the second loop is well-formed.
//
// The same shape is in CBMC's own source: `lispirep.cpp::irep2lisp`
// has two sequential range-fors:
//
//   for(const auto &irep : src.get_sub())              // vector<irept>
//   for(const auto &irep_entry : src.get_named_sub())  // map of pairs
//
// and the body of the second refers to `irep_entry.first`; `irep.cpp`
// and `merge_irep.cpp` have the same pattern.
//
// Synthetic container avoids pulling in libstdc++'s forward_list
// internals.

template <typename T>
struct iterator_t
{
  T *p;
  T &operator*() const
  {
    return *p;
  }
  iterator_t &operator++()
  {
    ++p;
    return *this;
  }
  bool operator!=(const iterator_t &other) const
  {
    return p != other.p;
  }
};

template <typename T>
struct list_t
{
  T data[4];
  iterator_t<T> begin()
  {
    return {&data[0]};
  }
  iterator_t<T> end()
  {
    return {&data[0]};
  }
};

struct pair_t
{
  int first;
  int second;
};

struct elem_t
{
  int x;
};

int test()
{
  list_t<elem_t> sub;
  list_t<pair_t> named_sub;
  int count = 0;

  // First range-for: deref → elem_t.
  for(const auto &e : sub)
  {
    count += e.x;
  }

  // Second range-for: deref → pair_t, so `entry.first` names
  // pair_t's member.
  for(const auto &entry : named_sub)
  {
    count += entry.first;
  }

  return count;
}

int main()
{
  return test();
}
