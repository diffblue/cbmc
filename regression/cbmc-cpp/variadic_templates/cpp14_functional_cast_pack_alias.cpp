// N5008 [expr.type.conv] + [temp.variadic]/9: expanding `A()...` (a
// functional cast over the pack) inside a member alias's decltype
// (`using result = decltype(probe(F(), A()...))`, the libc++
// __invokable_r shape) substitutes the pack element into the position of
// the callee: for A = int, each element of the expansion is the
// functional cast `int()`, a value-initialized int.
extern "C" void __CPROVER_assert(bool, const char *);
struct takeish
{
  int n_;
};
struct taker
{
  auto operator()(int n)
  {
    return takeish{n};
  }
};
template <class F, class... A>
decltype(F()(A()...)) probe(F, A...);
template <class F, class... A>
struct invokable
{
  using result = decltype(probe(F(), A()...));
};
int main()
{
  invokable<taker, int>::result r = taker{}(4);
  __CPROVER_assert(r.n_ == 4, "alias probe");
  __CPROVER_assert(r.n_ != 4, "WRONG (must FAIL)");
  return 0;
}
