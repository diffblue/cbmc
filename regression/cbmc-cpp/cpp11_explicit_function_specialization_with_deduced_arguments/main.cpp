// N5008 [temp.expl.spec]/11: template arguments of an explicit
// specialization of a function template that can be deduced from its
// function type ([temp.deduct.decl]) may be left unspecified.
template <typename T>
T f(T);
template <>
int *f<>(int *p)
{
  return p + 1;
}

template <typename T>
T g(T);
template <>
long g(long v)
{
  return v + 2;
}

// deduced from a reference parameter
template <typename T>
int h(const T &);
template <>
int h(const int &v)
{
  return v + 3;
}

// the trailing argument deduced, the first one given
template <typename R, typename T>
R conv(T);
template <>
long conv<long>(int v)
{
  return v + 4;
}

// two templates match: the more specialized one ([temp.deduct.decl]/2)
template <typename T>
int k(T)
{
  return 0;
}
template <typename T>
int k(T *)
{
  return 1;
}
template <>
int k(int *)
{
  return 5;
}

int main()
{
  int x[2] = {0, 0};
  __CPROVER_assert(f(&x[0]) == &x[1], "f<> deduced");
  __CPROVER_assert(f<int *>(&x[0]) == &x[1], "f<> called with f<int *>");
  __CPROVER_assert(g(1l) == 3, "no template argument list");
  __CPROVER_assert(g<long>(1l) == 3, "called with g<long>");
  __CPROVER_assert(h(1) == 4, "reference parameter");
  __CPROVER_assert(conv<long>(1) == 5, "trailing argument");
  __CPROVER_assert(k(&x[0]) == 5, "the more specialized template");
  __CPROVER_assert(k<int>(&x[0]) == 5, "called with k<int>");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
