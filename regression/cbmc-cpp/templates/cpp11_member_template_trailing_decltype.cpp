// Reduced from CBMC's own src/util/options.cpp (to_json family) to a
// header-free program: a member function template whose TRAILING RETURN
// TYPE dereferences a data member of CLASS type
// (`auto map(F f) const -> decltype(f(*b_))` with b_ a user iterator,
// [dcl.fct]/1 + [dcl.type.decltype]).  The call r.map(lambda) must deduce F
// and resolve the user operator* inside the trailing decltype; with a raw
// POINTER member instead of itert no user operator* would be involved.
extern "C" void __CPROVER_assert(bool, const char *);
struct pr
{
  int first, second;
};
struct itert
{
  pr *p_;
  pr &operator*() const
  {
    return *p_;
  }
};
template <class It>
struct ranget
{
  It b_;
  template <class F>
  auto map(F f) const -> decltype(f(*b_))
  {
    return f(*b_);
  }
};
int main()
{
  pr arr[1] = {{1, 21}};
  ranget<itert> r{itert{arr}};
  int v = r.map([](const pr &p) { return 2 * p.second; });
  __CPROVER_assert(v == 42, "trailing decltype through class iterator");
  return 0;
}
