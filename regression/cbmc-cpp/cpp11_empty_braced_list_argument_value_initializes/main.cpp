template <class T>
struct seq
{
  int n;
  seq() : n(0)
  {
  }
  // the body needs a default constructor of T, which P does not have: it
  // must not be instantiated, as nothing calls this constructor
  explicit seq(unsigned long k) : n((int)k)
  {
    T t;
    (void)t;
  }
  template <class It>
  seq(It first, It last) : n((int)(last - first))
  {
  }
};

struct P
{
  explicit P(int x) : v(x)
  {
  }
  int v;
};

int size_of(const seq<P> &s)
{
  return s.n;
}

int size_of_rvalue(seq<P> &&s)
{
  return s.n + 1;
}

int main()
{
  __CPROVER_assert(size_of({}) == 0, "const reference");
  __CPROVER_assert(size_of_rvalue({}) == 1, "rvalue reference");
  P ps[2] = {P(1), P(2)};
  __CPROVER_assert(size_of({ps, ps + 2}) == 2, "constructor template");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
