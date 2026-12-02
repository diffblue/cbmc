// N5008 [expr.delete]/8.1, /10: the dynamic type's operator delete is
// selected through an abstract base, and through a virtual base and a
// second base of a class with virtual bases.
int d_deletes = 0;
int e_deletes = 0;
int destroyed = 0;
struct B
{
  virtual ~B()
  {
  }
  virtual int f() = 0;
};
struct D : B
{
  int f()
  {
    return 1;
  }
  void operator delete(void *p)
  {
    ++d_deletes;
    ::operator delete(p);
  }
};
struct V
{
  virtual ~V()
  {
  }
};
struct A1 : virtual V
{
  int a1;
};
struct A2 : virtual V
{
  int a2;
};
struct E : A1, A2
{
  int e;
  ~E()
  {
    ++destroyed;
  }
  void operator delete(void *p)
  {
    ++e_deletes;
    ::operator delete(p);
  }
};
int main()
{
  B *b = new D;
  delete b;
  __CPROVER_assert(d_deletes == 1, "through an abstract base");
  V *v = new E;
  delete v;
  __CPROVER_assert(e_deletes == 1 && destroyed == 1, "through a virtual base");
  A2 *a2 = new E;
  delete a2;
  __CPROVER_assert(e_deletes == 2 && destroyed == 2, "through the second base");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
