struct text
{
  int n;
  text(int x) : n(x)
  {
  }
  text(const text &o) : n(o.n)
  {
  }
  ~text()
  {
  }
};

text operator+(text &&l, int r)
{
  l.n += r;
  return static_cast<text &&>(l);
}

struct layout
{
  text a;
  int k;
};

layout make()
{
  return layout{text{1} + 2, 3};
}

int main()
{
  layout l = make();
  __CPROVER_assert(l.a.n == 3 && l.k == 3, "aggregate with a call");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
