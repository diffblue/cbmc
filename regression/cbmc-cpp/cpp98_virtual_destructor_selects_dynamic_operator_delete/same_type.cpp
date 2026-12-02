// N5008 [expr.delete]/8.1: when the static type is the dynamic type, the
// deallocation function is that of the class itself, for the base and for
// the derived class.
int b_deletes = 0;
int d_deletes = 0;
struct B
{
  virtual ~B()
  {
  }
  void operator delete(void *p)
  {
    ++b_deletes;
    ::operator delete(p);
  }
};
struct D : B
{
  int d;
  void operator delete(void *p)
  {
    ++d_deletes;
    ::operator delete(p);
  }
};
int main()
{
  B *b = new B;
  delete b;
  __CPROVER_assert(b_deletes == 1 && d_deletes == 0, "a B: B's");
  D *d = new D;
  delete d;
  __CPROVER_assert(b_deletes == 1 && d_deletes == 1, "a D through a D *: D's");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
