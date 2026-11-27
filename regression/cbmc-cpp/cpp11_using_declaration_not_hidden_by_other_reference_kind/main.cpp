extern "C" void __CPROVER_assert(bool, const char *);
struct B
{
  int f(const int &)
  {
    return 1;
  }
  void f(int, int)
  {
  }
};
struct D : B
{
  using B::f;
  int f(int &&)
  {
    return 2;
  }
};
int main()
{
  D d;
  int x = 0;
  __CPROVER_assert(d.f(x) == 1, "lvalue: B::f(const int &)");
  __CPROVER_assert(d.f(0) == 2, "rvalue: D::f(int &&)");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
