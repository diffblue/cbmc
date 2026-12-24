// N5008 [temp.variadic]/9: the k-th instantiation of a pack expansion
// substitutes the k-th pack element INTO the pattern -- including the
// pattern's cv-qualifiers.  The pattern of `const Es &... e` is
// `const Es &`; for Tup<int, double, char> the replicated parameters must
// be `const int &, const double &, const char &`.
//
// If the replication dropped the pattern's `const`, the parameters would be
// non-const `int &, double &, char &`, which cannot bind rvalue arguments
// ([dcl.init.ref]/5), and the only viable constructor would leave the
// overload set ("found no match for symbol 'Tup'").  libstdc++'s
// std::make_tuple of arity >= 3 depends on this: tuple's converting
// constructor `tuple(const _Elements&... __elements)` has this pattern (the
// arity <= 2 tuple<_T1,_T2> partial specialization takes a different path).
//
// g++/clang++ accept and verify the value at runtime.
extern "C" void __CPROVER_assert(int, const char *);

template <typename... Es>
struct Tup
{
  int first;
  Tup(const Es &...e) : first(sum(e...))
  {
  }
  static int sum(int a, double b, char c)
  {
    return a + (int)b + (c == 'a');
  }
};

int main()
{
  // rvalue arguments bind to the constructor only if the replicated
  // parameters keep the pattern's const
  Tup<int, double, char> t(39, 2.0, 'a');
  __CPROVER_assert(t.first == 42, "const pack pattern preserved");
  return 0;
}
