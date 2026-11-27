extern "C" void __CPROVER_assert(bool, const char *);
struct V
{
  unsigned minor : 15;
};
unsigned cref(const unsigned &x)
{
  return x;
}
template <class T>
unsigned tcref(const T &x)
{
  return x;
}
template <class T>
unsigned fwd(T &&x)
{
  return x;
}
int main()
{
  V v{2};
  const V &c = v;
  __CPROVER_assert(cref(c.minor) == 2, "const reference parameter");
  __CPROVER_assert(tcref(c.minor) == 2, "const T reference parameter");
  __CPROVER_assert(fwd(c.minor) == 2, "forwarding reference, const lvalue");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
