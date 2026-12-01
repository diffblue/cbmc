#include <tuple>
#include <utility>

struct two
{
  int a, b;
  two(int x, int y) : a(x), b(y)
  {
  }
};

struct three
{
  int a, b, c;
  three(int x, int y, int z) : a(x), b(y), c(z)
  {
  }
};

int main()
{
  int i = 1, j = 2, k = 3;
  std::pair<two, three> p(
    std::piecewise_construct,
    std::forward_as_tuple(i, j),
    std::forward_as_tuple(k, i, j));
  __CPROVER_assert(p.first.a == 1 && p.first.b == 2, "first");
  __CPROVER_assert(
    p.second.a == 3 && p.second.b == 1 && p.second.c == 2, "second");
  std::pair<two, two> q(
    std::piecewise_construct, std::make_tuple(4, 5), std::make_tuple(6, 7));
  __CPROVER_assert(q.first.b == 5 && q.second.a == 6, "two and two");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
