// [temp.type]/1 + [temp.inst]/5: each specialization of a member function
// template is a distinct entity -- including *non-constexpr* ones.  When the
// template parameters do not appear in the parameter types (e.g.
// `template<class U> static unsigned sz()` returning sizeof(U)), the
// specializations share one function signature, yet sz<char>, sz<int> and
// sz<char[8]> must stay independent functions with their own bodies -- at
// run time, not only in constant expressions.  If they shared one body,
// sz<int> would return 1.

struct TC
{
  // deliberately NOT constexpr
  template <class U>
  static unsigned sz()
  {
    return sizeof(U);
  }
};

int main()
{
  unsigned a = TC::sz<char>();
  unsigned b = TC::sz<int>();
  unsigned c = TC::sz<char[8]>();
  __CPROVER_assert(a == 1, "sz<char> == 1");
  __CPROVER_assert(b == sizeof(int), "sz<int> distinct entity");
  __CPROVER_assert(c == 8, "sz<char[8]> distinct entity");
  // non-vacuity: holds only if the specializations share a body; must FAIL.
  __CPROVER_assert(
    b == 1, "WRONG: sz<int>==1 only under collision (must FAIL)");
  return 0;
}
