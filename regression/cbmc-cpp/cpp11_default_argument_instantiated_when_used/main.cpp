// N5008 [temp.inst]/12-13: the default argument of a templated function is
// instantiated only when a call uses it, each one independently
// (Example 8 below); [temp.deduct.general]/7: template argument deduction
// does not substitute into it.  C has no default constructor, so `comp =
// {}' cannot be instantiated for C, but a call that passes comp is valid --
// the shape of libstdc++'s ranges::make_heap(first, last, comp), which
// ranges::sort calls with a comparator that has no default constructor.

struct C
{
  explicit C(int &)
  {
  }
  bool operator()(int a, int b) const
  {
    return a < b;
  }
};

template <class It, class Comp = int>
int heap(It, It, Comp comp = {})
{
  return comp(1, 2) ? 1 : 0;
}

struct heap_fn
{
  template <class It, class Comp = int>
  int operator()(It, It, Comp comp = {}) const
  {
    return comp(1, 2) ? 2 : 0;
  }
};

template <class T>
int f(T x, T y = ydef(T()), T z = zdef(T()))
{
  return x.v + y.v + z.v;
}

struct A
{
  int v = 1;
};

A zdef(A)
{
  A a;
  a.v = 10;
  return a;
}

int main()
{
  int x = 0;
  int *p = &x;
  C c{x};
  heap_fn h;
  __CPROVER_assert(heap(p, p, c) == 1, "heap(p, p, c)");
  __CPROVER_assert(h(p, p, c) == 2, "h(p, p, c)");

  A a, b, d;
  b.v = 2;
  d.v = 3;
  __CPROVER_assert(f(a, b, d) == 6, "f(a, b, d)");
  __CPROVER_assert(f(a, b) == 13, "f(a, b)");
#ifdef YDEF
  f(a);
#endif
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
