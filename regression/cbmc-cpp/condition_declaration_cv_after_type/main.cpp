namespace ns
{
struct box
{
  int v;
  box(int x) : v(x)
  {
  }
  operator bool() const volatile
  {
    return v != 0;
  }
};
} // namespace ns

using ns::box;

int main()
{
  int k = 0;
  // the cv-qualifier follows the type name in the decl-specifier-seq
  if(ns::box const &b = ns::box(3))
    k += b.v;
  if(box const b = box(4))
    k += b.v;
  if(int const i = 5)
    k += i;
  if(const box volatile b = box(6))
    k += b.v;
  int m = 1;
  while(int const j = m)
  {
    k += j;
    m = 0;
  }
  switch(int const s = 7)
  {
  case 7:
    k += s;
  }
  __CPROVER_assert(k == 3 + 4 + 5 + 6 + 1 + 7, "cv after the type");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
