// A reference to a volatile-qualified type cannot bind to an rvalue.
struct S
{
  int v;
  S(int x) : v(x)
  {
  }
  operator bool() const volatile
  {
    return v != 0;
  }
};

int main()
{
  S s(5);
  if(const S volatile &a = s)
    __CPROVER_assert(a.v == 5, "binding to an lvalue is fine");
#ifdef ILL_FORMED
  if(const S volatile &b = S(6))
    __CPROVER_assert(b.v == 6, "must not compile");
#endif
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
