// Range-based for ([stmt.ranged]/1) whose declared type is a qualified
// or modified `auto` (`const auto&` here; the same rule covers `auto&`
// and `auto*`).
//
// For a class-typed range,
//
//     for(decl : range) body
//
// is equivalent to
//
//     auto && __range = range;
//     auto __begin = __range.begin();
//     auto __end   = __range.end();
//     for(; __begin != __end; ++__begin) {
//       decl = *__begin;
//       body
//     }
//
// and `decl`'s `auto` is deduced from `*__begin` ([dcl.type.auto.deduct]),
// for qualified forms such as `const auto&` as well as for bare `auto`.
// Member access on the loop variable is then well-formed; a deduction
// that left the type as `auto` would surface as
//
//     member operator requires struct/union type on left hand side
//     but got '<<type:auto>>'
//
// `for(const auto &x : container)` is the usual idiom for non-mutating
// range-for loops over a class-typed container.

template <typename T>
struct range_holder
{
  struct iterator
  {
    const T *ptr;
    bool operator!=(const iterator &o) const
    {
      return ptr != o.ptr;
    }
    iterator &operator++()
    {
      ++ptr;
      return *this;
    }
    const T &operator*() const
    {
      return *ptr;
    }
  };
  iterator begin() const
  {
    return {data};
  }
  iterator end() const
  {
    return {data + 3};
  }
  T data[3];
};

struct comp
{
  int x;
};

int main()
{
  range_holder<comp> r{{{1}, {2}, {3}}};
  int sum = 0;
  for(const auto &c : r)
    sum += c.x;
  // Bare `auto` should also still work.
  for(auto c : r)
    sum += c.x;
  return sum == 12 ? 0 : 1;
}
