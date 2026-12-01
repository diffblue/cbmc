// as irept's three-parameter constructor in CBMC's own smt2irep unit test
#include <vector>
struct id
{
  const char *s;
  id(const char *x) : s(x)
  {
  }
};
struct node
{
  id i;
  std::size_t n;
  explicit node(const id &x) : i(x), n(0)
  {
  }
  node(const id &x, const std::vector<int> &a, const std::vector<node> &b)
    : i(x), n(a.size() + b.size() + 1)
  {
  }
};
int f(node v)
{
  return (int)v.n;
}
int main()
{
  int r = f({"x", {}, {}});
  __CPROVER_assert(r == 1, "constructed from the list");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
