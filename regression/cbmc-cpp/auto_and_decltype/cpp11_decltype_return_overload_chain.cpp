// N5008 [temp.deduct]/[basic.scope.param]: resolving a function template whose
// trailing return type contains a `decltype` naming a parameter (e.g.
// `template <class C> auto make_range(C &c) -> ranget<decltype(c.begin())>`)
// must not be affected by a previous, unrelated resolution of the same
// template.
//
// The receiver uses the container overload and the argument the iterator
// overload, so both templates are considered for both calls; the parameter
// `c` named in the decltype must have the type deduced for the call being
// resolved, whatever was deduced for an earlier candidate.
//
// Reduced from CBMC's src/util/structured_data.cpp
// `make_range(components).concat(make_range(begin, end))`.

extern "C" void __CPROVER_assert(int, const char *);

template <typename It>
struct ranget
{
  It b, e;
  ranget(It b, It e) : b(b), e(e)
  {
  }
  int count() const
  {
    int n = 0;
    for(It i = b; i != e; ++i)
      ++n;
    return n;
  }
  // A member function template taking another range (mirrors range.h::concat).
  template <typename OtherIt>
  int concat_count(ranget<OtherIt> other) const
  {
    return count() + other.count();
  }
};

// iterator overload
template <typename It>
ranget<It> make_range(It begin, It end)
{
  return {begin, end};
}

// container overload with a trailing return type using decltype
template <typename C>
auto make_range(C &c) -> ranget<decltype(c.begin())>
{
  return {c.begin(), c.end()};
}

struct vec
{
  int a[5];
  int *begin()
  {
    return a;
  }
  int *end()
  {
    return a + 5;
  }
};

int main()
{
  vec v;
  // receiver: container-form make_range (trailing-return decltype);
  // argument: iterator-form make_range.
  int total = make_range(v).concat_count(make_range(v.begin(), v.begin() + 2));
  __CPROVER_assert(total == 7, "5 + 2 == 7");
  __CPROVER_assert(total == 99, "WRONG: must fail");
  return 0;
}
