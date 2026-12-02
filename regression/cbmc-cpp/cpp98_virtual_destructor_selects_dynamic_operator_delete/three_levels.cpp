// N5008 [expr.delete]/8.1, [class.dtor]/15: in a hierarchy A <- B <- C, the
// deallocation function of the dynamic type is the one a search in its
// scope finds: B's own for a B and for a C (inherited), A's for an A; also
// through a pointer to the middle class, whose destructor is virtual
// because it overrides A's ([class.dtor]/11).
int a_deletes = 0;
int b_deletes = 0;
int c_destroyed = 0;
struct A
{
  virtual ~A()
  {
  }
  void operator delete(void *p)
  {
    ++a_deletes;
    ::operator delete(p);
  }
};
struct B : A
{
  int b;
  void operator delete(void *p)
  {
    ++b_deletes;
    ::operator delete(p);
  }
};
struct C : B
{
  int c;
  ~C()
  {
    ++c_destroyed;
  }
};
int main()
{
  A *a = new C;
  delete a;
  __CPROVER_assert(
    c_destroyed == 1 && b_deletes == 1 && a_deletes == 0,
    "a C via an A *: B's");
  B *b = new C;
  delete b;
  __CPROVER_assert(
    c_destroyed == 2 && b_deletes == 2 && a_deletes == 0, "a C via a B *: B's");
  a = new B;
  delete a;
  __CPROVER_assert(b_deletes == 3 && a_deletes == 0, "a B via an A *: B's");
  a = new A;
  delete a;
  __CPROVER_assert(b_deletes == 3 && a_deletes == 1, "an A via an A *: A's");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
