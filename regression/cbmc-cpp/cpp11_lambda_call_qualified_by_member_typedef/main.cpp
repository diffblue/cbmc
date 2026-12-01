struct base
{
  int v;
  int get(int x) const
  {
    return v + x;
  }
};
struct derived : base
{
  typedef base supert;
  int get(int x) const
  {
    const auto super_get = [this](int y) { return supert::get(y); };
    const auto base_get = [this](int y) { return base::get(y) + 1; };
    return super_get(x) * 10 + base_get(x);
  }
};
int main()
{
  derived d;
  d.v = 1;
  __CPROVER_assert(d.get(2) == 34, "qualified base member in a lambda");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
