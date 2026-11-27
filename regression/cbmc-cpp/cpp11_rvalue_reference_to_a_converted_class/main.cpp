#include <utility>
#include <vector>

template <class T1, class T2>
struct two
{
  T1 first;
  T2 second;
  two(const T1 &a, const T2 &b) : first(a), second(b)
  {
  }
  template <class U1, class U2>
  two(two<U1, U2> &&p) : first(p.first), second(p.second)
  {
  }
};

struct base
{
  int b;
};

struct derived : base
{
  int d;
};

long by_rvalue_reference(two<long, int> &&x)
{
  return x.first + x.second;
}

int base_by_rvalue_reference(base &&x)
{
  return x.b;
}

enum E
{
  A,
  B
};

struct value
{
  std::vector<int> data;
  int v = 0;
  explicit value(int x) : v(x)
  {
  }
};

// a class with a conversion function, as CBMC's simplify_exprt::resultt
struct result
{
  int changed;
  value expr;
  operator value() const
  {
    return expr;
  }
  result(value e) : changed(1), expr(e)
  {
  }
};

result increment(const value &e)
{
  return value{e.v + 1};
}

int main()
{
  __CPROVER_assert(
    by_rvalue_reference(two<int, int>(2, 3)) == 5, "converting constructor");
  derived d;
  d.b = 4;
  d.d = 5;
  __CPROVER_assert(
    base_by_rvalue_reference(static_cast<derived &&>(d)) == 4,
    "derived to base");
  std::vector<std::pair<long, E>> v;
  v.push_back(std::make_pair(6, B));
  __CPROVER_assert(
    v.back().first == 6 && v.back().second == B, "push_back(make_pair)");
  value t{1};
  // operator=(value &&) and push_back(value &&) of the conversion's result
  t = increment(t);
  std::vector<value> values;
  values.push_back(increment(t));
  __CPROVER_assert(
    t.v == 2 && values.back().v == 3, "conversion function result");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
