// A member function taking a "const_iterator"-like type, called with an
// "iterator"-like argument, inside an instantiated function template body.
// The iterator -> const_iterator conversion is a user-defined conversion via
// a converting constructor template whose parameter is a class-template-id
// (Iter<Q, C>); Q is deduced from the argument ([temp.deduct.type]/3.3).
//
// This mirrors libstdc++ vector::erase(const_iterator, const_iterator) called
// (in std::erase_if's body) with iterator arguments.  The arguments
// c.begin() and c.end() are prvalues; only the target type's converting
// constructors take part in the conversion ([over.match.copy],
// [class.conv.ctor]/2).  If the call were not made, `n` would stay 3 and the
// assertion would fail.
template <typename P, typename C>
struct Iter
{
  P p;
  Iter() : p(0)
  {
  }
  template <typename Q>
  Iter(const Iter<Q, C> &) : p(0)
  {
  }
};
template <typename T>
struct Vec
{
  typedef T *pointer;
  typedef Iter<T *, Vec> iterator;
  typedef Iter<const T *, Vec> const_iterator;
  int n;
  iterator begin()
  {
    return iterator{};
  }
  iterator end()
  {
    return iterator{};
  }
  void erase(const_iterator, const_iterator)
  {
    n = n - 1;
  }
};
template <typename T>
void doit(Vec<T> &c)
{
  c.erase(c.begin(), c.end()); // iterator args -> const_iterator params
}
int main()
{
  Vec<int> v;
  v.n = 3;
  doit(v);
  __CPROVER_assert(
    v.n == 2, "member erase(iterator->const_iterator) in template body");
  return 0;
}
