#include <initializer_list>

struct node
{
  int v;
  node(int x) : v(x)
  {
  }
  node(const node &o) : v(o.v)
  {
  }
  virtual ~node()
  {
  }
};

struct leaf : node
{
  leaf(int x) : node(x)
  {
  }
};

struct nodes
{
  int n;
  nodes(std::initializer_list<node> l) : n((int)l.size())
  {
  }
};

int pick(node)
{
  return 1;
}

int pick(const nodes &)
{
  return 2;
}

int main()
{
  leaf l{3};
  node n{4};
  // [over.ics.list]/7: Conversion and Exact Match rank, better than the
  // user-defined conversion to nodes
  __CPROVER_assert(pick({l}) == 1, "derived");
  __CPROVER_assert(pick({n}) == 1, "same class");
  __CPROVER_assert(pick({n, n}) == 2, "two elements");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
