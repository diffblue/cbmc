// N5008 [temp.variadic], [dcl.spec.auto]: a std::apply-like helper that
// expands a pack of indices (an alias of an integer_sequence specialization)
// into array subscripts, with a deduced (C++14) return type
extern "C" void __CPROVER_assert(bool, const char *);
template <typename T, T... Is>
struct integer_sequence
{
};
template <unsigned long... Is>
using index_sequence = integer_sequence<unsigned long, Is...>;
template <typename F, typename Tuple, unsigned long... Is>
auto apply_impl(F f, Tuple &t, index_sequence<Is...>)
{
  return f(t.data[Is]...);
}
struct triple
{
  int data[3];
};
struct sum3
{
  int operator()(int a, int b, int c) const
  {
    return a + 10 * b + 100 * c;
  }
};
int main()
{
  triple t = {{1, 2, 3}};
  sum3 f;
  index_sequence<0, 1, 2> seq;
  int r = apply_impl(f, t, seq);
  __CPROVER_assert(r == 321, "indices expanded in order");
  index_sequence<2, 2, 0> seq2;
  int s = apply_impl(f, t, seq2);
  __CPROVER_assert(s == 133, "repeated and reordered indices");
  __CPROVER_assert(r != 321, "WRONG (must FAIL)");
  return 0;
}
