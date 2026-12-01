#include <initializer_list>

struct jsont
{
  int v = 0;
  jsont() = default;
  explicit jsont(int x) : v(x)
  {
  }

protected:
  jsont(int kind, int x) : v(kind + x)
  {
  }
};

struct json_objectt : jsont
{
  explicit json_objectt(int x) : jsont(x)
  {
  }
};

struct json_arrayt : jsont
{
  int n = 0;
  int sum = 0;
  json_arrayt() = default;
  explicit json_arrayt(std::initializer_list<jsont> &&l)
  {
    n = static_cast<int>(l.size());
    for(const auto &e : l)
      sum += e.v;
  }
};

int main()
{
  json_objectt lhs{1};
  json_objectt rhs{2};
  // N5008 [over.match.list]/1.1: the initializer-list constructor is not
  // viable for the list {{lhs, rhs}}, whose element {lhs, rhs} does not
  // initialize a jsont; by /1.2 the element is the constructor's argument
  auto a = json_arrayt{{lhs, rhs}};
  __CPROVER_assert(a.n == 2 && a.sum == 3, "elements");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
