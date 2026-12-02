// A ctor-initializer belongs to a constructor only.
struct S
{
  int x;
  void f() : x(1)
  {
  }
};
int main()
{
  S s;
  s.f();
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
