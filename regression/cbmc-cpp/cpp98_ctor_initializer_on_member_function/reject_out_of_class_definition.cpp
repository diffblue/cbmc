// A ctor-initializer belongs to a constructor only.
struct S
{
  int x;
  void f();
};
void S::f() : x(1)
{
}
int main()
{
  S s;
  s.f();
}
