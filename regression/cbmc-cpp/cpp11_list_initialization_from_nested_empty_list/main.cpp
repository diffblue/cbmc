#include <map>
#include <vector>
struct sd
{
  explicit sd(std::map<int, int> data) : n(data.size() + 10)
  {
  }
  std::size_t n;
};
struct v
{
  int k;
};
struct w
{
  explicit w(v x) : k(x.k + 1)
  {
  }
  int k;
};
// as smt_get_value_responset and its valuation_pairt
struct pair_like
{
  pair_like() = delete;
  explicit pair_like(int x) : v(x)
  {
  }
  int v;
};
struct response
{
  explicit response(std::vector<pair_like> pairs) : n(pairs.size() + 20)
  {
  }
  std::size_t n;
};
struct holder
{
  w member{{}};
};
int main()
{
  sd empty_data{{}};
  w a{{}};
  auto b = w{{}};
  holder h;
  // the {} value-initializes the std::vector parameter; its size constructor
  // would value-initialize elements, which pair_like does not allow
  auto r = response{{}};
  __CPROVER_assert(empty_data.n == 10, "map from {}");
  __CPROVER_assert(a.k == 1 && b.k == 1, "aggregate from {}");
  __CPROVER_assert(h.member.k == 1, "member from {}");
  __CPROVER_assert(r.n == 20, "vector from {}");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
